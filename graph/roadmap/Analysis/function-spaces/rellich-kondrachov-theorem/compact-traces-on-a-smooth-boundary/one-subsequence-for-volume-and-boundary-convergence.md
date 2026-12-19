# One subsequence for volume and boundary convergence

Let $\Omega\subset\mathbb R^d$ be a bounded domain with smooth boundary $\Sigma$. Write $Tv$ for the boundary trace of $v\in H^1(\Omega)$; volume norms use Lebesgue measure on $\Omega$ and boundary norms use surface measure on $\Sigma$. Suppose $v_n\in H^1(\Omega)$ and $\|v_n\|_{L^2(\Omega)}+\|\nabla v_n\|_{L^2(\Omega)}\le M$ for all $n$. There exist $v\in H^1(\Omega)$ and a single subsequence $(v_{n_k})$ with

$$\|v_{n_k}-v\|_{L^2(\Omega)}\longrightarrow0,\qquad \|Tv_{n_k}-Tv\|_{L^2(\Sigma)}\longrightarrow0.$$

The boundary limit is the trace of the **same** volume limit, not a separately chosen function on $\Sigma$. No zero boundary condition is required.

## Depends on

- [Has Smooth Boundary](../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/sets-with-smooth-boundary-in-boundaryless-manifo/has-smooth-boundary.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [Sobolev trace theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md)
- [Surface measure on the boundary](../../../../Biology/biophysics/active-matter-and-continuum-mechanics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)

## Proof depends on

- [Boundary trace estimate with arbitrarily small gradient term](boundary-trace-estimate-with-arbitrarily-small-gradient-term.md): apply the estimate to the subsequence minus its limit. For each fixed positive epsilon the volume term tends to zero and the gradient difference stays uniformly bounded. Then let epsilon decrease to zero.
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md): pass to a further subsequence converging in the volume norm. Continuity of the inclusion and uniqueness of weak limits identify its strong limit with the Sobolev weak limit.
- [Completeness of Sobolev spaces on open domains](../../sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the sequence is bounded in the volume Sobolev Hilbert space.
- [Riesz representation theorem for Hilbert spaces](../../../hilbert-spaces/riesz-representation-hilbert.md): identify the weak topology of the Hilbert ball with the weak-star topology of its dual ball via the Riesz correspondence.
- [Banach–Alaoglu–Bourbaki theorem](../../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md): the dual ball is weak-star compact; under the Hilbert identification this gives weak compactness of the Sobolev ball.
- [Eberlein–Šmulian theorem](../../../banach-spaces/duality-and-weak-topologies/eberlein-smulian.md): extract a weakly convergent subsequence in the Hilbert ball, with limit in the same Sobolev space.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=370), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §13.1.1, Theorem 13.1.3(ii), p. 360; see also Theorem 13.1.1 for Hilbert weak subsequences and (13.1.6) for the trace estimate. Ivrii lists these facts as inputs to the variational argument, rather than proving this assertion on p. 360.
