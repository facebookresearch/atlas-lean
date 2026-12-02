# Higher functor objects, evaluation and maximal cores

In Rezk's complete Segal-space model, the internal exponential Y^X of complete Segal spaces X,Y is complete. Its evaluation, identity, composition and currying maps come from the Cartesian closed structure of simplicial spaces. Its degree-zero Kan complex is Map(X,Y), which computes the derived mapping space because X is cofibrant and Y is fibrant. Completeness identifies equivalence arrows in Y^X with paths in this space. For higher categories use the derived strong, lax and oplax functor constructions below, and use the Γ-localized mapping spaces for the symmetric monoidal case.

## Depends on

- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Maximal cores and their derived universal mapping property](maximal-core-universal-map.md)
- [Enriched categories and full functor mapping objects](../../../enriched-categories/development-route/enriched-functor-mapping.md)
- [Enriched Yoneda, weighted limits and Kan extension](../../../enriched-categories/development-route/enriched-yoneda-kan.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](../../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md)

## Expansion

1. The Rezk internal functor object Y^X, its completeness and its degree-zero derived mapping space.
2. Equivalence arrows and paths in that object space, giving the one-fold core interpretation.
3. Evaluation, identity, composition and currying through the Cartesian closed universal property.
4. Strong, lax and oplax functor objects between complete n-fold Segal spaces.
5. Symmetric monoidal Γ diagrams, their derived mapping spaces, and their lax/oplax functor objects.
6. The named local weak classes and derived presentation comparisons used in each construction.

## Source-specific criteria

### One-fold functors and core spaces

Let X,Y be complete Segal spaces. Theorem 7.2 and Corollary 7.3 of Rezk make Y^X a fibrant complete Segal space. Section 2.3 defines the exponential and its degree-zero space Map(X,Y). Proposition 6.4(4), applied to Y^X, identifies its equivalences with paths in this object space; this is the space of functors and equivalences between them. Since cofibrations in CSS are monomorphisms, every object is cofibrant, so Map(X,Y) represents RMap_CSS(X,Y).

### Higher strong and (op)lax functor objects

Fix the complete n-fold Segal presentation on the [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md). For complete n-fold Segal spaces B,C, the strong internal functor object [B,C] has the derived universal property

RMap(Z,[B,C]) ≃ RMap(Z ×^h B,C).

Johnson-Freyd–Scheimbauer give this strong construction in Definition 5.14 and the paragraph following Corollary 5.19. Their Corollary 5.19 also constructs complete n-fold Segal objects Fun^lax(B,C) and Fun^oplax(B,C). Remark 5.20 identifies their object spaces with RMap(B,C), while their arrow and higher-cell spaces record the chosen strong, lax or oplax transformations. Keep this choice attached to the functor object.

### Symmetric monoidal functors

A symmetric monoidal complete n-fold Segal space is a functor Fin_* → CSS_n satisfying A⟨m⟩ ≃ A⟨1⟩^m, including the condition A⟨0⟩ ≃ *. Definitions 3.3 and 3.6 of Calaque–Scheimbauer specify these objects and their symmetric monoidal functors via the localized Γ-diagram model. Johnson-Freyd–Scheimbauer, Example A.11, supplies its product presentation; Lemma A.6 specifies its derived mapping spaces. Corollary 6.9 constructs complete n-fold spaces of symmetric monoidal lax and oplax functors. Use those constructions and their stated transformation types.

### Model closure and weak classes

Rezk's one-fold CSS model is Cartesian, so its exponential closure is available directly. The higher strong functor object above is characterized by its derived universal property in the named complete n-fold presentation. The Γ case uses the stated Γ-localized diagram model and the corresponding symmetric monoidal mapping spaces.

The [Segal and complete Segal-space presentations](../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md#levelwise-and-localized-weak-equivalences) distinguishes ambient levelwise weak equivalences from Rezk CSS weak equivalences. Proposition 7.6 of Rezk identifies the tests on complete Segal spaces. For projective/injective versions of the same higher presentation, use the identity Quillen equivalence of Johnson-Freyd–Scheimbauer, Lemma A.8; product-presentation comparisons are Proposition A.9.

## References

- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://doi.org/10.1090/S0002-9947-00-02653-2), *Transactions of the American Mathematical Society* 353 (2001), 973–1007, Section 2.3, Proposition 6.4(4), Theorem 7.2, Corollary 7.3, Proposition 7.6 and Theorem 7.7; [readable author version](https://arxiv.org/pdf/math/9811037v3#page=15).
- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), *Advances in Mathematics* 307 (2017), 147–223, Definition 5.14, Corollary 5.19 and Remark 5.20, Corollary 6.9 and Appendix A, Lemmas A.6 and A.8, Proposition A.9 and Example A.11; [readable author version](https://arxiv.org/pdf/1502.06526v3#page=30).
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), *Algebraic & Geometric Topology* 19 (2019), 533–655, Remark 1.20 and Definitions 3.1, 3.3 and 3.6; [published PDF](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=35).
