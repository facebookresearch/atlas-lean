# Tensor induction along finite free cyclic sets

For a symmetric monoidal infinity-category $C$ and $p\ge1$, there is a symmetric monoidal functor

$$N(\mathrm{Free}_{C_p})\times_{N\mathrm{Fin}}\operatorname{Env}(C^\otimes)\longrightarrow\operatorname{Fun}(BC_p,\operatorname{Env}(C^\otimes)).$$

It sends a free set $S$ labeled by $(X_{\bar s})_{\bar s\in S/C_p}$ to the tuple indexed by $S$, with label $X_{\bar s}$ at $s$, and the permutation $C_p$-action. Every fiber of an equivariant map has one point from each selected source torsor, so its operadic maps are induced by the original orbit-indexed maps.

## Construction

Reindex the tuple along $S\to\bar S$. Equivariant torsor isomorphisms identify the source fibers with the orbit-indexed inputs of each operation. Symmetric tensor coherence makes this reindexing functorial and compatible with disjoint union, without a torsor trivialization.

## Depends on

- [Finite free cyclic sets and their torsor decomposition](finite-free-cyclic-sets.md)
- [The symmetric monoidal envelope of an infinity-operad](../../../../../../CategoryTheory/monoidal-categories/higher-algebra/infinity-operads/monoidal-envelopes/active-monoidal-envelope.md)
- [Symmetric monoidal infinity-category](../../../../../../CategoryTheory/monoidal-categories/higher-algebra/derived-morita-theory/monoidal-categories-and-algebras/symmetric-monoidal-infinity-category.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica221(2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionIII.3.6, pp300–301; full finite-free-set functor construction.
