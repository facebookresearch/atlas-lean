# Constant diagrams and zero evaluation form a Quillen adjunction

Let $n\ge0$ and let $\mathcal M_n$ be the category of functors $(\Delta^{\mathrm{op}})^n\to\mathbf{SSet}$ with the projective or the injective version of the [model structure for complete $n$-fold Segal spaces](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md); for $n=0$ it is the Kan–Quillen model structure on simplicial sets. For a simplicial set $K$ let $c_nK$ be the constant diagram with value $K$, and for a diagram $X$ let $e_nX=X_{0,\dots,0}$ be its value at $([0],\dots,[0])$.

The functors form a simplicially enriched adjunction $c_n\dashv e_n$, and it is a [Quillen adjunction](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md) between the Kan–Quillen model structure on $\mathbf{SSet}$ and $\mathcal M_n$: the functor $c_n$ preserves cofibrations and trivial cofibrations, and $e_n$ preserves fibrations and trivial fibrations. Moreover $c_n(K\times L)=c_nK\times c_nL$ for all simplicial sets $K$ and $L$, so $c_n$ is compatible with the simplicial tensors.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Quillen adjunctions](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/is-quillen-adjunction.md)

## Proof depends on

- [Constant diagrams are left adjoint to evaluation at a terminal object](constant-diagrams-and-zero-evaluation.md)
- [Enriched and monoidal left Bousfield localization](../../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md), for the cofibrations and weak equivalences of a localization.
- [A right adjoint preserving fibrations and trivial fibrations gives a Quillen adjunction](../../../../Topology/homotopical-algebra/quillen-adjunctions-and-quillen-functors/mk-of-preserves-fibrations.md)

## Expansion

A good expansion treats the projective and the injective diagram structures separately and then passes to the localization once.

## Sources

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), Advances in Mathematics 307 (2017), 147–223, Lemma A.6 and Example A.10 (not read; unverified), for the model structures only. The Quillen property is derived here.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), Algebraic & Geometric Topology 19 (2019), 533–655, §2.3.1 and Remark 2.13, pp. 556–557 (not read; unverified), for complete $n$-fold Segal spaces only.
