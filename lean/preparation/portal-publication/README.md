# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must entropy saturation have support size divisible by the dimension? (Thio et al., Appendix A)

## Original statement

    Let \(d\ge 1\) and let \(R\) be any mutually unbiased Kirkwood–Dirac representation or any Gross–Wigner representation of \(n\ge 1\) qudits of the same positive odd local dimension \(q\), with \(d=q^n\). For a complex \(d\times d\) Hermitian positive semidefinite matrix \(\rho\) of trace one, write \(Q_\lambda=\operatorname{Tr}(\rho S_\lambda^\dagger)\) for its coordinates in \(R\) and \(\tau=\operatorname{Tr}(\rho^2)\) for its purity.
    
    Suppose all coordinates \(Q_\lambda\) are real and nonnegative, \(1/d\le \tau\le 1\), and the entropy attains the fixed-purity lower bound
    \[
    -\sum_{\lambda\in\Lambda} Q_\lambda\ln Q_\lambda
       =-\ln\tau+\ln d.
    \]
    Must the support size \(D=\#\{\lambda\in\Lambda:Q_\lambda\ne 0\}\) equal \(\delta d\) for an integer \(1\le\delta\le d\)?

## Source or original work

    Jonathan J. Thio, Stephan De Bièvre, Crispin H. W. Barnes and David R. M. Arvidsson-Shukur, Tight Quasiprobabilistic Entropic Uncertainty Relations for Discrete Quantum Systems, arXiv:2611.04009v1 (2026). Appendix A, printed p. 6, right column immediately before Lemma 2 (archive locator A1.p8.1), “Whether these are the only possible D-values for which saturation occurs is not clear in general.”

## Definitions and assumptions

    The coordinate set \(\Lambda\) has \(d^2\) elements. In the Kirkwood–Dirac case the frame operators are the ordered products of the rank-one projectors of two orthonormal bases with squared overlaps \(1/d\), as in Eq. (17). In the Gross–Wigner case use the normalized phase-space operators of Eqs. (19)–(20) and their tensor products, in any orthonormal basis and with any relabeling of the coordinates. All logarithms are natural and \(0\ln 0=0\).
