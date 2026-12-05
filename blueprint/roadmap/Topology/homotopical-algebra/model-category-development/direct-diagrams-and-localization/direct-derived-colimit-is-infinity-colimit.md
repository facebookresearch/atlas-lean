# Derived direct colimits compute infinity-colimits

In the preceding direct diagram model, suppose M is simplicial. For a strict D:J→M, choose a cofibrant diagram replacement Q_JD→D. The image of colim_JQ_JD in L(M) is colim_{NJ}D. This is a natural equivalence on the full localized diagram category.

## Proof sketch

The direct model is simplicial: the relative latching map of the diagram
pushout-product with a simplicial cofibration is the pushout-product of
the relative latching map with that cofibration. This follows since
latching colimits and tensors preserve colimits; the simplicial model
axiom then supplies the required cofibrations and trivial cofibrations.

For a strict diagram $D$, take a cofibrant replacement $QD\to D$ in
the direct model. For a fibrant replacement $RY$ of the target, the
constant diagram at $RY$ is fibrant. Apply Cisinski's mapping-space
comparison to each enriched mapping object from a cofibrant source
to a fibrant target. The enriched colimit adjunction identifies
$\operatorname{Map}(\olim_J QD,RY)$ with
$\operatorname{Map}(QD,\operatorname{const}RY)$. The diagram
localization comparison now identifies the second as the space of
coherent maps from $D$ to the constant $Y$ diagram. The adjunction sends
the identity to the actual colimit cocone, giving its universal property.

## Depends on

- [The model of direct diagrams and its colimit adjunction](direct-diagram-model-and-colimit-adjunction.md)
- [Simplicial model category](../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/simplicial-model-category.md)
- [Infinity-categorical localization at a class of maps](../../../../CategoryTheory/localization-of-categories/infinity-localizations/infinity-categorical-localization.md)

## Proof depends on

- [Full diagram localization of a complete model category](model-category-full-diagram-localization.md)

## Expansion

Identify the replacement cocone with the universal coherent cocone.

## Sources

- Mark Hovey, Model Categories, Mathematical Surveys and Monographs 63, AMS (1999) — [published source](https://doi.org/10.1090/surv/063), Theorem 5.1.3 and Corollary 5.1.6, pp 120–123.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 7.9.8 and Proposition 7.10.13, with the mapping-space criterion of 7.10.7.
