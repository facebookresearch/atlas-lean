# The lax equalizer of infinity-functors

For infinity-categories $C,D$ and functors $F,G:C\to D$, define the lax equalizer (inserter)

$$\operatorname{LEq}(F,G)=C\times_{D\times D}\operatorname{Fun}(\Delta^1,D),$$

using $(F,G)$ and endpoint evaluation $(\mathrm{ev}_0,\mathrm{ev}_1)$. Objects are pairs $(c,\alpha:F(c)\to G(c))$. Morphisms include the commuting-square homotopy and all higher coherence supplied by this infinity-category pullback.

## Construction

Take the displayed simplicial pullback in the chosen quasi-category models. Endpoint evaluation is a categorical fibration, so this pullback is an infinity-category and represents the homotopy pullback. The construction retains the arrow and its higher coherence rather than only a pair of objects.

## Depends on

- [Quasi-categories and inner horn fillers](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category.md)
- [Functor objects into quasi-categories are quasi-categories](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)
- [Limit in an infinity-category](../infinity-limit.md)

## Proof depends on

- [The inserter square is a homotopy pullback](lax-equalizer-homotopy-pullback.md)


## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018),203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), DefinitionII.1.4 p241; represented pullback in PropositionII.1.5(i) pp242–243.
