# Complete multi-fold Segal model structures

For each finite n ≥ 1, use the category Fun((Δᵒᵖ)^n,SSet) and the complete n-fold Segal presentation of Johnson-Freyd–Scheimbauer, Example A.10. Its localizing maps impose Segal composition, completeness and essential constancy after a zero coordinate. A fibrant object is a diagram fibrant in the chosen projective or injective structure that is local for these maps. At height zero use the Kan–Quillen model on SSet.

## Depends on

- [Segal and complete Segal-space presentations](../../infinity-categories/models/complete-segal-presentations.md)
- [Diagram model structures and realization](../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Enriched and monoidal left Bousfield localization](../../../Topology/homotopical-algebra/model-category-development/left-bousfield-localization.md)

## Expansion

1. Finite heights, with the height-zero Kan–Quillen model.
2. The product simplex indexing category and the Segal, completeness and essential-constancy maps defining the Lurie presentation (Δ^n,F_n).
3. The local-object fibrancy dictionary and its complete globular n-fold Segal interpretation.
4. Functorial replacement and derived mapping spaces in the named localization.
5. Simplicial enrichment, tensors and cotensors inherited from the diagram model, with the Cartesian CSS property at height one stated by Rezk's theorem.
6. The projective/injective identity Quillen equivalence and the product-presentation comparisons.
7. The precisely defined levelwise-versus-CSS weak-class boundary in the one-fold walking-isomorphism example.
8. The special Γ presentation for symmetric monoidal complete n-fold Segal spaces, with its localizing maps and weak class named separately.

## Source-specific criteria

### The complete globular n-fold presentation

In one simplicial coordinate use the Segal spine inclusions and the completeness map K → Δ[0] of Johnson-Freyd–Scheimbauer, Example A.10. Here

\[
K = \Delta[0] \amalg_{\Delta[1]} \Delta[3] \amalg_{\Delta[1]} \Delta[0].
\]

where the first map Δ[1] → Δ[3] selects vertices 0,2 and the second selects vertices 1,3. This K is the source's stated test. The Rezk walking-isomorphism E is the one-fold completeness test on the preceding page.

For n coordinates, take these maps externally tensored with representables in the remaining coordinates. Add the essential-constancy maps that collapse all coordinates after a zero coordinate to zero. This is the presentation (Δ^n,F_n) called the Lurie presentation in Example A.10; its equivalent smaller Barwick completeness set is also described there. Distinguish complete n-uple Segal spaces, which impose coordinatewise Segal and completeness conditions, from the globular complete n-fold objects obtained by adding essential constancy.

### Model structures and comparisons

The localization and its fibrancy dictionary follow from Lemma A.6 for left proper cellular simplicial coefficients; Remark A.7 supplies both projective and injective versions for combinatorial coefficients. These hypotheses apply to SSet. Where both versions exist, their identity comparison is a left Quillen equivalence (Lemma A.8). Proposition A.9 identifies iterated presentation objects with objects for the product presentation, including the coordinate-exchange comparison.

Derived mapping spaces use cofibrant and fibrant replacements in this localization. The simplicial enrichment is inherited from the diagram model (Lemma A.6). For the one-fold Rezk CSS model, Cartesian compatibility and exponent fibrancy are Theorem 7.2 and Corollary 7.3 of Rezk. The [Segal and complete Segal-space presentations](../../infinity-categories/models/complete-segal-presentations.md#levelwise-and-localized-weak-equivalences) states a strict inclusion only between its explicitly defined ambient levelwise and CSS weak classes.

### Symmetric monoidal Γ objects

Use the presentation (Γ,E_Γ) of Example A.4, where Γ = Fin_*ᵒᵖ and E_Γ consists of the Segal maps from m copies of the representable at ⟨1⟩ to the representable at ⟨m⟩, including m = 0. Example A.11 forms the product presentation (Γ,E_Γ) ⊗ (Δ^n,F_n). Its local objects are symmetric monoidal complete n-fold Segal spaces. Equivalently, they are functors Fin_* → CSS_n satisfying A⟨m⟩ ≃ A⟨1⟩^m and A⟨0⟩ ≃ *, with the Segal collapse maps (Calaque–Scheimbauer, Definitions 3.1 and 3.3). The weak class is the local equivalence class of this product presentation.

## References

- Theo Johnson-Freyd and Claudia Scheimbauer, [*(Op)lax natural transformations, twisted quantum field theories, and “even higher” Morita categories*](https://doi.org/10.1016/j.aim.2016.11.014), *Advances in Mathematics* 307 (2017), 147–223, Appendix A, Definitions A.3 and A.5, Lemmas A.6 and A.8, Remark A.7, Proposition A.9 and Examples A.4, A.10 and A.11; [readable author version](https://arxiv.org/pdf/1502.06526v3#page=54).
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), *Algebraic & Geometric Topology* 19 (2019), 533–655, Sections 2.1–2.3 and Definitions 3.1 and 3.3; [published PDF](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=35).
- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://doi.org/10.1090/S0002-9947-00-02653-2), *Transactions of the American Mathematical Society* 353 (2001), 973–1007, Theorem 7.2, Corollary 7.3, Proposition 7.6 and Theorem 7.7; [readable author version](https://arxiv.org/pdf/math/9811037v3#page=15).
