# Full diagram localization of a complete model category

For a locally U-small ordinary model category M with all U-small limits/colimits and functorial factorizations, and every U-small ordinary J, the canonical functor L(M^J)→Fun(NJ,L(M)) is an equivalence of full infinity-categories. M^J is localized at objectwise weak equivalences.

## Proof sketch

The model's cofibrations and weak equivalences give the homotopy
cocomplete structure of Cisinski §7.7: small coproducts of cofibrant
objects, and sequential compositions of cofibrations and trivial
cofibrations, satisfy the required closure by the lifting properties.
The weak equivalences are saturated. Indeed, applying the localization
universal property against nerves of ordinary categories identifies the
homotopy category with ordinary localization, where model weak
equivalences are exactly the maps made invertible. With the chosen
functorial factorizations this verifies Example 7.9.6. Theorem 7.9.8
uses the left adjoint to evaluation at each index to compare maps from
point-induced diagrams. The category-of-elements colimit presentation
extends the comparison to arbitrary sources and supplies essential
surjectivity by conservativity. The result compares full functor
infinity-categories, not just diagrams in the homotopy category.

## Depends on

- [An ordinary model-category structure](../model-and-enriched-tensor-foundations/ordinary-model-category.md)
- [Complete and cocomplete category context](../model-and-enriched-tensor-foundations/complete-and-cocomplete-category-context.md)
- [Infinity-categorical localization at a class of maps](../../../../CategoryTheory/localization-of-categories/infinity-localizations/infinity-categorical-localization.md)

## Expansion

Construct the coherent diagram comparison and verify its universal property.

## Sources

- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Definition 7.7.2 (p. 397); Definition 7.9.4, Example 7.9.6 and Theorem 7.9.8 (pp. 408–409) for the hereditary criterion and comparison.
- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Definition 1.1.3 for the lifting and factorization axioms and Theorem 1.2.10(iv) for detection of weak equivalences by the ordinary homotopy category.
