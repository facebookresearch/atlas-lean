# Stationary iterative methods

A splitting $A = M - N$ turns $Ax = b$ into the fixed-point iteration $x_{k+1} = M^{-1}N x_k + M^{-1}b$, which converges for every right-hand side and every starting vector exactly when the spectral radius of $M^{-1}N$ is less than $1$. For a matrix $A = D - E - F$ with nonzero diagonal $D$ and strictly lower and upper parts $-E$ and $-F$, the Jacobi, Gauss–Seidel and SOR iterations take $M = D$, $M = D - E$ and $M = D/\omega - E$; diagonal dominance, irreducibility, positive definiteness and consistent ordering give their convergence and, for SOR, the optimal relaxation parameter.

## Splittings and convergence

- [Splitting iteration](splitting-iteration.md)
- [Powers of a matrix tend to zero exactly when its spectral radius is less than one](matrix-powers-tend-to-zero.md)
- [Convergence of stationary iterations](convergence-of-stationary-iterations.md)
- [Convergence of Richardson's iteration](richardson-iteration-converges.md)
- [Regular splittings and M-matrices](regular-splittings-and-m-matrices/README.md)

## Jacobi and Gauss–Seidel

- [Jacobi iteration](jacobi-and-gauss-seidel-iteration-matrices.md)
- [Gauss–Seidel iteration](gauss-seidel-iteration.md)
- [Gauss–Seidel converges for strictly diagonally dominant matrices](gauss-seidel-converges-for-strictly-diagonally-dominant-matrices.md)
- [Irreducible matrix](irreducible-matrix.md)
- [Eigenvalues on the boundary of the Gershgorin region](taussky-boundary-theorem.md)
- [Irreducibly diagonally dominant matrices are nonsingular](irreducibly-diagonally-dominant-matrices-are-nonsingular.md)
- [Jacobi and Gauss–Seidel converge for irreducibly diagonally dominant matrices](jacobi-and-gauss-seidel-converge-for-irreducibly-diagonally-dominant-matrices.md)

## Successive overrelaxation

- [Successive overrelaxation](sor-iteration.md)
- [Ostrowski–Reich theorem](ostrowski-reich-theorem.md)
- [Consistently ordered matrix](consistently-ordered-matrix.md)
- [Young's relation between SOR and Jacobi eigenvalues](young-sor-jacobi-eigenvalue-relation.md)
- [For two-cyclic matrices the Gauss–Seidel spectral radius is the square of the Jacobi one](gauss-seidel-spectral-radius-is-the-square-of-jacobi.md)
- [Optimal SOR parameter](optimal-sor-parameter.md)

## Projection methods

- [Projection methods for linear systems](projection-methods-for-linear-systems/README.md)

## Related topics

- [Convergence of the Jacobi method](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/jacobi-method/README.md): the Jacobi iteration for strictly diagonally dominant matrices.
- [Conjugate gradient method](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/conjugate-gradient-method/README.md) and [GMRES](../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/README.md): Krylov methods, which accelerate such iterations.
- [Spectral radius formula in a complex Banach algebra](../../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

- [Colorable support](colorable-support.md)

- [Of block tridiagonal](of-block-tridiagonal.md)

- [Continuous splitting Step](continuous-splitting-step.md)

- [Eq diagonal add strict Lower Part add transpose](eq-diagonal-add-strict-lower-part-add-tr.md)

- [Is Unit det gauss Seidel Preconditioner](is-unit-det-gauss-seidel-preconditioner.md)

- [Is Unit det jacobi Preconditioner](is-unit-det-jacobi-preconditioner.md)

- [Is Unit det sor Preconditioner](is-unit-det-sor-preconditioner.md)

- [Limit of a splitting iteration](mul-vec-eq-of-tendsto-splitting-step.md)

- [Sor Step one](sor-step-one.md)

- [Splitting Step eq iff mul Vec eq](splitting-step-eq-iff-mul-vec-eq.md)

- [Fixed points solve the original system](splitting-step-eq-self-iff.md)

- [Preconditioned fixed-point equation](splitting-step-eq-self-iff-preconditione.md)

- [Iteration matrix of a splitting](splitting-iteration-matrix-eq.md)

- [Is Support Irreducible](is-support-irreducible.md)

- [Of reachable](of-reachable.md)

- [Is Support Irreducible iff cut](is-support-irreducible-iff-cut.md)

- [Is Support Irreducible iff no zero lower block](is-support-irreducible-iff-no-zero-lower.md)

- [Is Fixed Pt iff residual eq zero](is-fixed-pt-iff-residual-eq-zero.md)

- [Left mul Vec step](left-mul-vec-step.md)

- [Step eq add residual](step-eq-add-residual.md)

- [Support irreducibility from nonzero off-diagonal entries](of-forall-ne-zero.md)

- [Support irreducibility passes to the transpose](transpose.md)

- [Support irreducibility of the transpose](is-support-irreducible-transpose-iff.md)

- [Is Petrov Galerkin Approximation](is-petrov-galerkin-approximation.md)

- [Petrov Galerkin iff eq of is Unit det](petrov-galerkin-iff-eq-of-is-unit-det.md)

- [Reduced Petrov–Galerkin system](petrov-galerkin-iff-exists.md)
