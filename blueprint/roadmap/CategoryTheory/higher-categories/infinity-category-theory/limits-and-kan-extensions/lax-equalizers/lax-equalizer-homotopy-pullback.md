# The inserter square is a homotopy pullback

For functors $F,G:C\to D$ of infinity-categories, the simplicial pullback of endpoint evaluation $D^{\Delta^1}\to D\times D$ along $(F,G)$ computes the infinity-categorical pullback. In particular its simplicial set is a quasi-category.

## Proof sketch

Endpoint evaluation is a categorical fibration by the endpoint restriction criterion. A pullback of a categorical fibration between fibrant Joyal objects computes the homotopy pullback. Thus the strict pullback used in the inserter has the required universal mapping-space property.

## Depends on

- [Quasi-categories and inner horn fillers](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category.md)
- [Functor objects into quasi-categories are quasi-categories](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)
- [Limit in an infinity-category](../infinity-limit.md)

## Proof depends on

- [Categorical fibrations are inner fibrations with equivalence lifting](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/categorical-fibration-criterion.md)


## Expansion

- Prove that endpoint restriction D^Δ1→D×D is a categorical fibration, then compare its pullback between Joyal-fibrant objects with the infinity-categorical pullback. The general categorical-fibration criterion is a separate input.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionII.1.5(i), pp242–243; proof cites HTT Corollaries2.3.2.5 and2.4.6.5.
