# Energy and mass of nodal pieces

Let $u$ be a real mixed Dirichlet–Robin eigenfunction for $\lambda$ on a connected bounded smooth domain $\Omega\subset\mathbb R^d$, $d\ge2$. Write $R$ for the Robin part and $T$ for the trace, and set $Q(v)=\int_\Omega |\nabla v|^2\,dx+\alpha\int_R |Tv|^2\,dS$ on the mixed form domain. For finitely many distinct nodal domains $U_i$, let $w_i$ agree with $u$ on $U_i$ and be zero elsewhere in $\Omega$. In the nodal-domain argument these pieces are used as admissible, linearly independent trial functions. For real $c_i$,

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

Attach a justification that the zero-extended nodal pieces lie in the mixed form domain and may be used as weak test functions, including the trace on the Robin part; the proof of Theorem 13.3.4 uses admissibility without proving that truncation step.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §13.3.2, proof of Theorem 13.3.4, p. 372](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=382), University of Toronto APM346, 7 June 2021 snapshot: in dimension $d\ge2$ the proof gives independence, mass and energy splitting, and the energy identity for each nodal piece by integration by parts. It uses the pieces as form-domain functions; it does not prove the Sobolev truncation or trace result. The mixed energy and boundary conditions are (13.1.1)–(13.1.5), p. 359.
