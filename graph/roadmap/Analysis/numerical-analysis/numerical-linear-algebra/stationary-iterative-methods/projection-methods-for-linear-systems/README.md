# Projection methods for linear systems

A projection method for $Ax = b$ seeks an approximation in an affine search space $x_0 + \mathcal{K}$ whose residual is orthogonal to a constraint space $\mathcal{L}$. Taking $\mathcal{L} = \mathcal{K}$ for a symmetric positive definite matrix minimizes the energy norm of the error, and taking $\mathcal{L} = A\mathcal{K}$ minimizes the residual; with one-dimensional spaces these give the steepest descent and minimal residual iterations, whose convergence rates come from the Kantorovich inequality and from the field of values. Krylov subspace methods such as conjugate gradients and GMRES are the many-dimensional cases.

- [Projection method](projection-method.md)
- [The projected system is nonsingular in the two standard cases](projected-system-is-nonsingular.md)
- [Galerkin projection minimizes the energy norm of the error](galerkin-projection-minimizes-the-energy-norm-of-the-error.md)
- [Minimal residual projection minimizes the residual](minimal-residual-projection-minimizes-the-residual.md)
- [Steepest descent iteration](steepest-descent-iteration.md)
- [Convergence of steepest descent](steepest-descent-converges.md)
- [Convergence of the minimal residual iteration](minimal-residual-iteration-converges.md)
- [Elman field-of-values convergence bound for nonsymmetric GMRES](elman-field-of-values-gmres-bound.md)
- [GMRES residual norms of a complex linear system](gmres-residual-norms-of-a-complex-linear-system.md)
- [GMRES residual norms from a nested orthonormal basis of the Krylov residual spaces](gmres-residual-norms-from-a-nested-orthonormal-basis.md)
- [Characteristic polynomial of a companion matrix](characteristic-polynomial-of-a-companion-matrix.md)
- [The Krylov matrix of a matrix similar to a companion-form matrix](krylov-matrix-of-a-conjugated-companion-form-matrix.md)
- [Any nonincreasing GMRES convergence curve is possible with any nonzero spectrum](any-nonincreasing-gmres-convergence-curve-is-possible.md)

## Related topics

- [Conjugate gradient method](../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/README.md)
- [Kantorovich inequality](../../../../inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/kantorovich-inequality.md)
