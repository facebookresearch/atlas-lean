# Eigenvalue error bounds

A posteriori bounds for computed eigenvalues: for a Hermitian matrix, a unit vector $\tilde u$ with residual $r = A\tilde u - \tilde\lambda \tilde u$ certifies an eigenvalue within $\|r\|_2$ of $\tilde\lambda$, and when $\tilde\lambda$ is the Rayleigh quotient the error is of order $\|r\|_2^2$ divided by the spectral gap (Kato–Temple). The power method produces such approximations for the dominant eigenvalue; its analysis for a general matrix uses the spectral projectors onto the generalized eigenspaces, and Gerschgorin's discs and Wielandt deflation locate and separate eigenvalues. Inverse iteration, the power method for $(A - \sigma I)^{-1}$, targets the eigenvalue closest to a shift $\sigma$. The Davis–Kahan theorem is an a priori counterpart for eigenvectors: it bounds how far a perturbation of a real symmetric matrix turns an eigenspace, in terms of the eigengap.

- [Residual bound for eigenvalues of a Hermitian matrix](residual-bound-for-hermitian-eigenvalues.md)
- [Residual bound on an eigenvalue-free interval around a Rayleigh quotient](rayleigh-quotient-residual-lemma.md)
- [Kato–Temple inequality](kato-temple-inequality.md)
- [Rayleigh quotient error and the spectral gap](rayleigh-quotient-error-and-the-spectral-gap.md)
- [Residual bound on the angle to an eigenspace](eigenvector-angle-residual-bound.md)
- [Eigenvalue multisets depend continuously on the matrix](eigenvalue-multisets-depend-continuously-on-the-matrix.md)
- [An isolated union of Gerschgorin discs holds as many eigenvalues as discs](eigenvalue-count-in-isolated-gerschgorin-discs.md)
- [Davis–Kahan sin θ theorem with a population eigengap](davis-kahan-sin-theta-theorem.md)

## The power method

- [Spectral projectors of a square matrix](spectral-projectors.md)
- [Spectral decomposition of a square matrix](spectral-decomposition-of-a-square-matrix.md)
- [Rate of convergence of the power iterates](power-iterates-converge-at-the-rate-of-the-subdominant-eigenvalues.md)
- [Convergence of the power method](convergence-of-the-power-method.md)
- [Convergence of the power method with max-component normalization](normalized-power-method-converges.md)
- [Convergence of inverse iteration](convergence-of-inverse-iteration.md)
- [Spectral Projector](spectral-projector.md)
- [Convergence of subspace iteration](subspace-iteration-converges.md)
- [Wielandt deflation](wielandt-deflation.md)
- [Gerschgorin's circle theorem](gerschgorin-circle-theorem.md)

## Spectral projectors from an internal sum of generalized eigenspaces

- [Spectral projector onto a generalized eigenspace](projector.md)
- [Projector apply mem](projector-apply-mem.md)
- [Projector eq self of mem](projector-eq-self-of-mem.md)
- [Projector eq zero of mem](projector-eq-zero-of-mem.md)
- [Range projector](range-projector.md)
- [Projector mul self](projector-mul-self.md)
- [Projector mul of ne](projector-mul-of-ne.md)
- [Sum projector](sum-projector.md)
- [Eq projector of range of mul](eq-projector-of-range-of-mul.md)

## Davis–Kahan bounds with a population eigengap

- [Sin Principal Angles Norm](sin-principal-angles-norm.md)

## Related topics

- [Power iteration](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/power-iteration-and-the-rayleigh-quotient/README.md): the symmetric case of the power method, with linear convergence of the iterates and quadratic accuracy of the Rayleigh quotient.
- [Bauer–Fike theorem](../../../operator-theory/eigenvalue-inequalities/bauer-fike-theorem/README.md): perturbation bounds for the spectrum.
- [Arnoldi and Lanczos iterations](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/arnoldi-and-lanczos-iterations/README.md): Krylov methods, whose Ritz values these bounds assess.
