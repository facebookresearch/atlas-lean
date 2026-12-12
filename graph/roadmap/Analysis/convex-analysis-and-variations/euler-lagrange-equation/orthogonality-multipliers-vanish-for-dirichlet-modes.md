# Orthogonality multipliers vanish for Dirichlet eigenmodes

On a bounded smooth domain $\Omega\subset\mathbb R^n$, take nonzero, mutually orthogonal real Dirichlet eigenfunctions $u_1,\ldots,u_{s-1}$, with $-\Delta u_k=\lambda_k u_k$. Use the real inner product $(v,w)=\int_\Omega vw\,dx$. Consider the Dirichlet energy $\tfrac12\int_\Omega|\nabla u|^2\,dx$ with fixed nonzero $L^2$ norm and constraints $(u,u_k)=0$. All fields vanish on $\partial\Omega$.

At a classical stationary point the multiplier equation has the form

$$-\Delta u-\lambda u=\sum_{j=1}^{s-1}\mu_j u_j.$$

Every coefficient $\mu_j$ is zero. Thus the multiplier $\lambda$ for the fixed norm is an eigenvalue and $u$ is one of its eigenfunctions. This cancellation does not require the earlier eigenvalues to be distinct.

## Depends on

- [Dirichlet energy of a bilinear form and a load](../../partial-differential-equations/weak-solutions-of-elliptic-equations/energy.md): with zero load and $B(v,w)=\int_\Omega\nabla v\cdot\nabla w\,dx$, this is the functional $B(u,u)/2$ being varied.
- [Continuous derivatives up to the boundary](../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): use classical fields with two continuous derivatives up to the boundary for the Green identity.
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md): the unknown is constrained to the orthogonal complement of the earlier modes.
- [Sobolev space $H^1_0(U)$](../../partial-differential-equations/weak-solutions-of-elliptic-equations/mem-h10-on.md): the Dirichlet condition is zero boundary trace.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the normalization is in the real square-integrable space on the domain.

## Proof depends on

- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md): normalize each of $u,u_1,\ldots,u_{s-1}$ to compute the mutually orthogonal line projections. Subtracting them from a variation gives a direction tangent to all the constraints, as verified in the PR description.
- [First variation and Euler–Lagrange equations on jet bundles](../../../Physics/relativity-and-mathematical-physics/lagrangian-field-theory-on-jet-bundles/lagrangian-density-and-euler-lagrange-field-equations.md): apply the field equation to the density $\tfrac12|\nabla u|^2-\tfrac12\lambda u^2-\sum_j\mu_j u_ju$. The constraints have independent differentials since $u,u_1,\ldots,u_{s-1}$ are nonzero and mutually orthogonal.
- [Green's second identity](../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): both boundary values are zero, so $(-\Delta u,u_k)=(u,-\Delta u_k)$. Testing the multiplier equation gives $\mu_k\|u_k\|_2^2=(\lambda_k-\lambda)(u,u_k)=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, APM346](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=323), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.4.3, Remark 10.4.2 and worked Example 10.4.3(a)–(b), (10.4.20)–(10.4.26), pp. 313–314. For the distinction between a stationary point and a minimizing next mode on a bounded smooth domain, see §13.1.2, Theorem 13.1.4(iii), p. 360.
