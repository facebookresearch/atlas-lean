# Energy and mass of nodal pieces

Let $\Omega\subset\mathbb R^d$, $d\ge2$, be a connected bounded smooth domain, $D$ its Dirichlet part, $R=\partial\Omega\setminus D$, $T$ the Sobolev trace and $\alpha$ a real constant. Write $K=\{v\in H^1(\Omega):Tv=0\text{ on }D\}$. Let $u\in K$ be a nonzero real weak eigenfunction: for all $v\in K$, $\int_\Omega\nabla u\cdot\nabla v+\alpha\int_R Tu\,Tv=\lambda\int_\Omega uv$, using volume and surface measure respectively. Denote the associated quadratic form by $Q$. For finitely many distinct nodal domains $U_i$, extend $u|_{U_i}$ by zero to obtain $w_i$. These functions belong to $K$, are linearly independent and, for real $c_i$, satisfy

$$\left\|\sum_i c_iw_i\right\|_{L^2(\Omega)}^2=\sum_i c_i^2\|w_i\|_{L^2(\Omega)}^2,\qquad Q\left(\sum_i c_iw_i\right)=\sum_i c_i^2 Q(w_i),\qquad Q(w_i)=\lambda\|w_i\|_{L^2(\Omega)}^2.$$

These identities concern the quadratic form, not a claim that each zero-extended piece is an eigenfunction on all of $\Omega$.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](../robin-penalties-and-the-dirichlet-limit/energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Normal Derivative](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md)
- [Domain with `Cᵏ` boundary](../../../../../Biology/cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/has-boundary-of-class.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Nodal domains of a real Laplacian eigenfunction](nodal-domains-of-a-real-laplacian-eigenfunction.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Surface measure on the boundary](../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Connected space](../../../../../Topology/general-topology/connectedness/connected-space.md)

## Proof depends on

- [Weak partial derivative on an open set](../../weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Sobolev trace theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)

## Expansion

Attach a justification that the zero-extended nodal pieces lie in the mixed form domain and may be used as weak test functions, including the trace on the Robin part; the proof of Theorem 13.3.4 uses admissibility without proving that truncation step.

## Sources

- Victor Ivrii, [*Partial Differential Equations*, §13.3.2, proof of Theorem 13.3.4, p. 372](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=382), University of Toronto APM346, 7 June 2021 snapshot: in dimension $d\ge2$ the proof gives independence, mass and energy splitting, and the energy identity for each nodal piece by integration by parts. It uses the pieces as form-domain functions; it does not prove the Sobolev truncation or trace result. The mixed energy and boundary conditions are (13.1.1)–(13.1.5), p. 359.
