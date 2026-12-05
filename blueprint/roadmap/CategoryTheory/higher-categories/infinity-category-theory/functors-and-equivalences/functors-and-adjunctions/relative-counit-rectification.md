# A relative counit can be chosen strictly over the base

Let p:C→E and q:D→E be categorical fibrations of quasi-categories, let qF=p, and let F⊣G have counit ε:FG→id_D with θ=qε:pG→q an equivalence. There are an equivalent right adjoint G′ with pG′=q and an adjunction counit ε′:FG′→id_D whose image under q is the identity natural transformation of q.

## Proof sketch

The categorical fibration Fun(D,p) lifts θ to an equivalence η:G→G′ with pη=θ. In Fun(D,D), the two edges Fη and ε form an outer horn; its base triangle is the degeneracy of θ with final edge id_q. The relative outer-horn lift for the equivalence Fη supplies ε′ mapped exactly to id_q and a coherent triangle ε′∘Fη≃ε. Transport of the adjunction along η makes ε′ an adjunction counit. All maps are formed in the functor quasi-category, so the construction retains naturality.

## Depends on

- [Right adjoint relative to a base infinity-category](relative-right-adjoint.md)
- [Categorical fibrations are inner fibrations with equivalence lifting](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/categorical-fibration-criterion.md)

## Proof depends on

- [Functor objects preserve categorical fibrations](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/functor-objects-preserve-categorical-fibrations.md)
- [An equivalence edge permits the relative outer-horn lift](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/outer-horn-lift-along-equivalence.md)
- [Natural equivalences are detected pointwise](../../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/pointwise-functor-equivalence.md)

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Appendix D, p. 114, definition (D.1) and Remark D.2, relative adjunction in Cat∞/E.
- Jacob Lurie, [*Higher Topos Theory*, corrected author edition of 2 August 2012](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Annals of Mathematics Studies 170, Princeton University Press (2009), Corollary 2.4.6.5 (categorical fibrations lift equivalences) and Proposition 2.4.1.5, dualized, with the cocartesian outer-horn criterion in §2.4.1. Applied to the functor quasi-categories, these give the strict lifts in the proof; the slice adjunction itself is the content of Bachmann–Hoyois, Remark D.2.
