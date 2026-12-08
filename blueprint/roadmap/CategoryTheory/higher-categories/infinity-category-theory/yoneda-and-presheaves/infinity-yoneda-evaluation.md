# Higher Yoneda evaluation for arbitrary presheaves

For a U-small infinity-category C, c∈C and F∈P_U(C), evaluation at the identity of c gives an equivalence Map_(P_U(C))(j(c),F)≃F(c), natural in c and F. Mapping spaces are interpreted in the enclosing universe; the comparison identifies their essential U-size. In particular j(c) corepresents the evaluation functor P_U(C)→S_U.

## Proof sketch

Use the chosen locally Kan enriched replacement and its projective presheaf model. The enriched representable at c is cofibrant and fibrant; against a fibrant diagram the simplicially enriched Yoneda isomorphism computes the derived mapping space as evaluation at c. Transport through the coherent diagram/functor comparison and its evaluation compatibility, identifying the representable with the chosen higher j(c). This proves the result for every presheaf, not only another representable.

## Depends on

- [The higher Yoneda embedding](infinity-yoneda-embedding.md)
- [Space-valued presheaves on a small infinity-category](infinity-presheaf-category.md)
- [Mapping Space](../../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/mapping-space.md)

## Proof depends on

- [The simplicially enriched Yoneda lemma](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/simplicial-enriched-yoneda.md)
- [Projective model structure on simplicial enriched diagrams](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/projective-simplicial-presheaf-model-structure.md)
- [Singular realization gives a locally Kan enriched replacement](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/singular-realization-enriched-fibrant-replacement.md)
- [Enriched diagrams present the coherent functor infinity-category](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/enriched-diagram-functor-comparison.md)
- [Enriched evaluation presents the derived diagram mapping object](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/enriched-diagrams-and-rectification/enriched-diagram-evaluation-comparison.md)
- [Coherent nerve preserves derived mapping spaces](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/coherent-nerve-mapping-comparison.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Lemma 5.1.5.2, corepresentability of evaluation; §5.1.3/Proposition 5.1.3.1 enriched model route.
- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press (2022) — [source edition](https://emilyriehl.github.io/files/elements.pdf), Theorem A.3.11, enriched Yoneda evaluation.
