# Pointwise left Kan extension

Fix U contained in V contained in W. Let u:C→D have U-small C and a possibly U-large V-small infinity-category D. Suppose every comma infinity-category C×_D D_/d is essentially U-small and E admits all colimits indexed by these comma categories. Then restriction u*:Fun(D,E)→Fun(C,E) has a left adjoint Lan_u, with (Lan_u F)(d)=colim_(c,u(c)→d)F(c). E need not admit other U-colimits or all V-colimits. Functor categories are formed in the enclosing W.

## Proof sketch

Realize u by its coherent mapping-cylinder correspondence, with C as its first full fibre and D as its last fibre. Its comma category at d is the displayed incoming-arrow category; the admitted colimits give the local universal cocones. The source extension criterion assembles them coherently and its general mapping-cylinder adjunction theorem identifies the resulting functor as left adjoint to restriction. Only the stated essentially U-small comma colimits of E are used.

## Depends on

- [Colimit in an infinity-category](../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Infinity-categories of cones and cocones](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)
- [Adjunction of infinity-categories](../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Functor objects into quasi-categories are quasi-categories](../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)

## Proof depends on

- [Cocartesian fibrations classify covariant category-valued diagrams](../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/cocartesian-fibration-classification.md)
- [Right fibrations classify contravariant space-valued diagrams](../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/right-fibration-classification.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 4.3.2.13; Corollary 4.3.2.16 and Proposition 4.3.2.17; Definitions 4.3.3.1–4.3.3.2 and Proposition 4.3.3.7, mapping-cylinder extension and adjunction.
