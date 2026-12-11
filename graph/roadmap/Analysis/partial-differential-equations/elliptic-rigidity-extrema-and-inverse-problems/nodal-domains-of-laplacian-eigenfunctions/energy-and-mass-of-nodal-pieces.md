# Energy and mass of nodal pieces

Let $u$ be a real mixed Dirichlet–Robin eigenfunction for $\lambda$ on a connected bounded smooth domain $\Omega$. Use the energy $Q(v)=\int_\Omega |\nabla v|^2\,dx+\alpha\int_R|Tv|^2\,dS$ on $H^1$ functions with zero trace on the Dirichlet part; $T$ is the boundary trace and $R$ is the Robin part. For finitely many distinct nodal domains $U_i$ of $u$, let $w_i=u$ on $U_i$ and $w_i=0$ elsewhere in $\Omega$. The $w_i$ belong to the form domain and are linearly independent. For real $c_i$,

$$\left\|\sum_i c_iw_i\right\|_{L^2(\Omega)}^2=\sum_i c_i^2\|w_i\|_{L^2(\Omega)}^2,\qquad Q\left(\sum_i c_iw_i\right)=\sum_i c_i^2 Q(w_i),\qquad Q(w_i)=\lambda\|w_i\|_{L^2(\Omega)}^2.$$

These identities concern the quadratic form, not a claim that each zero-extended piece is an eigenfunction on all of $\Omega$.

## Depends on

- [Nodal domains of a real Laplacian eigenfunction](nodal-domains-of-a-real-laplacian-eigenfunction.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Weak partial derivative on an open set](../../weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)

## Expansion

Attach the Sobolev truncation and testing of the weak eigenvalue equation by a zero-extended nodal piece, including its boundary trace, in the proof of Theorem 13.3.4, p. 372.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=382), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.3.2, proof of Theorem 13.3.4, p. 372, the two displayed splittings and the subsequent integration-by-parts identity for each piece; §13.1.1, (13.1.1)–(13.1.5), p. 359.
