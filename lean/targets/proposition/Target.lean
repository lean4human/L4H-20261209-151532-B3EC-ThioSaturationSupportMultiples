import Mathlib

open scoped BigOperators Matrix ComplexOrder

/-- The primitive phase in the Gross–Wigner representation. -/
noncomputable def ThioSaturationSupportMultiples.windowRoot (q : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / q)

/-- The cyclic shift sends the standard basis vector indexed by i to i + 1. -/
noncomputable def ThioSaturationSupportMultiples.shiftMatrix (q : ℕ) [NeZero q] : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.circulant (fun i : ZMod q => if i = 1 then 1 else 0)

/-- The clock acts diagonally in the standard basis. -/
noncomputable def ThioSaturationSupportMultiples.clockMatrix (q : ℕ) : Matrix (ZMod q) (ZMod q) ℂ :=
  Matrix.diagonal (fun i : ZMod q => ThioSaturationSupportMultiples.windowRoot q ^ i.val)

noncomputable def ThioSaturationSupportMultiples.displacement (q : ℕ) [NeZero q] (a b : ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  ThioSaturationSupportMultiples.shiftMatrix q ^ a.val *
    ThioSaturationSupportMultiples.clockMatrix q ^ b.val

/-- The phase-adjusted Weyl displacement in the convention of Eq. (19). -/
noncomputable def ThioSaturationSupportMultiples.grossDisplacement (q : ℕ) [NeZero q] (a b : ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  ThioSaturationSupportMultiples.windowRoot q ^ (a * b * (((q + 1) / 2 : ℕ) : ZMod q)).val •
    ThioSaturationSupportMultiples.displacement q a b

/-- The source's sum, including its factor `1/q²`. -/
noncomputable def ThioSaturationSupportMultiples.grossOrigin (q : ℕ) [NeZero q] : Matrix (ZMod q) (ZMod q) ℂ :=
  ((q : ℂ) ^ 2)⁻¹ •
    ∑ a : ZMod q, ∑ b : ZMod q, ThioSaturationSupportMultiples.grossDisplacement q a b

/-- Local phase-space operators obtained by conjugating the origin by a displacement. -/
noncomputable def ThioSaturationSupportMultiples.grossLocal (q : ℕ) [NeZero q] (a b : ZMod q) :
    Matrix (ZMod q) (ZMod q) ℂ :=
  ThioSaturationSupportMultiples.grossDisplacement q a b * ThioSaturationSupportMultiples.grossOrigin q *
    (ThioSaturationSupportMultiples.grossDisplacement q a b)ᴴ

/-- Tensor product over the local odd dimensions, written on the dependent product basis. -/
noncomputable def ThioSaturationSupportMultiples.grossTensor (n : ℕ) (q : Fin n → ℕ) (hq : ∀ k : Fin n, NeZero (q k))
    (a b i j : (k : Fin n) → ZMod (q k)) : ℂ :=
  ∏ k : Fin n, @ThioSaturationSupportMultiples.grossLocal (q k) (hq k) (a k) (b k) (i k) (j k)

/-- Rank-one projector of a column of a complex orthonormal basis matrix. -/
noncomputable def ThioSaturationSupportMultiples.columnProjector {I : Type} (U : Matrix I I ℂ) (a : I) : Matrix I I ℂ :=
  Matrix.vecMulVec (fun i : I => U i a) (fun j : I => star (U j a))

/-- Source MUB-KD frames, Eq. (17), with both complete bases and all overlaps. -/
def ThioSaturationSupportMultiples.IsMUBKD {I L : Type} [Fintype I] [DecidableEq I]
    (S : L → Matrix I I ℂ) : Prop :=
  ∃ A B : Matrix I I ℂ, Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧
    (∀ a b : I, Complex.normSq (∑ i : I, star (A i a) * B i b) = (Fintype.card I : ℝ)⁻¹) ∧
    ∃ labels : L ≃ I × I, ∀ l : L,
      S l = ThioSaturationSupportMultiples.columnProjector A (labels l).1 *
        ThioSaturationSupportMultiples.columnProjector B (labels l).2

/-- Exact odd-local Gross tensor frames, allowing relabeling and an arbitrary orthonormal
computational basis. The dual operators are `card I • S l` as in Eq. (20). -/
def ThioSaturationSupportMultiples.IsGross {I L : Type} [Fintype I] [DecidableEq I]
    (S : L → Matrix I I ℂ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ Odd q ∧ ∃ hq : NeZero q,
    ∃ n : ℕ, 0 < n ∧ ∃ basis : I ≃ (Fin n → ZMod q),
    ∃ labels : L ≃ ((Fin n → ZMod q) × (Fin n → ZMod q)),
    ∃ U : Matrix I I ℂ, Uᴴ * U = 1 ∧ ∀ l : L,
      S l = U * (show Matrix I I ℂ from fun i j : I =>
        ThioSaturationSupportMultiples.grossTensor n (fun _ => q) (fun _ => hq)
          (labels l).1 (labels l).2 (basis i) (basis j)) * Uᴴ

/-- The MUB Kirkwood–Dirac and odd-local Gross–Wigner source classes. -/
def ThioSaturationSupportMultiples.IsSourceFrame {I L : Type} [Fintype I] [DecidableEq I]
    (S : L → Matrix I I ℂ) : Prop :=
  ThioSaturationSupportMultiples.IsMUBKD S ∨ ThioSaturationSupportMultiples.IsGross S

/-- Eq. (9), before taking a real part. -/
noncomputable def ThioSaturationSupportMultiples.coordinate {I : Type} [Fintype I] (rho S : Matrix I I ℂ) : ℂ :=
  Matrix.trace (rho * Sᴴ)

/-- Number of nonzero coordinates. -/
noncomputable def ThioSaturationSupportMultiples.coordinateSupport {L : Type} [Fintype L] (Q : L → ℂ) : ℕ :=
  (Finset.univ.filter fun l : L => Q l ≠ 0).card

/-- Natural-log Shannon entropy with zero contribution at zero. -/
noncomputable def ThioSaturationSupportMultiples.coordinateEntropy {L : Type} [Fintype L] (Q : L → ℂ) : ℝ :=
  ∑ l : L, Real.negMulLog (Q l).re

/-- Thio et al., Appendix A, p. 6. Every state saturating the fixed-purity bound
in one of the source representations has a support size divisible by the dimension. -/
def wishpool_target_prop : Prop :=
  ∀ (I L : Type) [Fintype I] [DecidableEq I] [Fintype L],
    0 < Fintype.card I →
    ∀ (S : L → Matrix I I ℂ), ThioSaturationSupportMultiples.IsSourceFrame S →
    ∀ rho : Matrix I I ℂ, rho.PosSemidef → Matrix.trace rho = 1 →
    let Q : L → ℂ := fun l : L => ThioSaturationSupportMultiples.coordinate rho (S l)
    let tau : ℝ := (Matrix.trace (rho * rho)).re
    (∀ l : L, (Q l).im = 0 ∧ 0 ≤ (Q l).re) →
    (Fintype.card I : ℝ)⁻¹ ≤ tau → tau ≤ 1 →
    ThioSaturationSupportMultiples.coordinateEntropy Q = -Real.log tau + Real.log (Fintype.card I) →
    ∃ delta : ℕ, 1 ≤ delta ∧ delta ≤ Fintype.card I ∧
      ThioSaturationSupportMultiples.coordinateSupport Q = delta * Fintype.card I
