# Local constancy and parity of the difference of phase signatures

Let $X$ be a smooth manifold of dimension $n$ and $\Lambda\subset T^*X\setminus 0$ a conic Lagrangian submanifold. Fix $\rho_0\in\Lambda$. Let $\varphi(x,\theta)$ and $\psi(x,\theta')$ be nondegenerate phase functions with $N$ and $N'$ fiber variables, respectively, parametrizing the same $\Lambda$ near $\rho_0$.

Choose local branches on which the map $(x,\theta)\mapsto(x,\partial_x\varphi)$ from $\partial_\theta\varphi=0$ and the corresponding map for $\psi$ are diffeomorphisms onto a common neighborhood in $\Lambda$. For $\rho$ there, let $\sigma_\varphi(\rho)$ be the signature of $\partial^2_{\theta\theta}\varphi$ at the critical point corresponding to $\rho$. Define $\sigma_\psi(\rho)$ similarly using $\theta'$. Signature counts positive eigenvalues minus negative eigenvalues with multiplicity, ignoring zero eigenvalues.

There is a neighborhood $U$ of $\rho_0$ in $\Lambda$ and an integer $k$ such that

$$
\sigma_\varphi(\rho)-\sigma_\psi(\rho)=k\quad(\rho\in U),
\qquad k\equiv N-N'\pmod 2.
$$

The individual signatures can jump. Nondegeneracy requires full rank of the differential of the fiber critical equations, not invertibility or constant rank of the fiber Hessian.

## Depends on

- [Conic Lagrangian submanifolds of $T^*X \setminus 0$](conic-lagrangian-submanifolds-of-cotangent-bundle.md)
- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Hessian matrix](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Diagonalization of quadratic forms](../../../LinearAlgebra/bilinear-and-quadratic-forms/diagonalization-of-quadratic-forms.md)

## Proof depends on

- [A constrained signature formula with a singular fiber block](a-constrained-signature-formula-with-a-singular-fiber-block.md)
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Symmetry of the Hessian](../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix-symmetric.md)
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)
- [Spectral theorem for Hermitian matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md): use real symmetric matrices.
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Expansion

- Choose one symmetric matrix whose graph is transverse to $T_{\rho_0}\Lambda$ in common cotangent coordinates.
- Compare the two full Hessian blocks after subtracting this matrix from their base blocks, allowing the projection of $T_\rho\Lambda$ to change dimension.

## Sources

- L. Hörmander, *Fourier integral operators. I*, *Acta Mathematica* 127 (1971), 79–183, <https://doi.org/10.1007/bf02392052>, Sections 3.2–4.2 (not read; unverified), for differences of phase signatures.
- The result in this form is derived here.
