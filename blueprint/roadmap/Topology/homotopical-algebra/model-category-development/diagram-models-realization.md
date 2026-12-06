# Diagram model structures and realization

For suitable small indexing categories, construct projective, injective and Reedy model structures from the corresponding conventional hypotheses. Construct enriched diagram mappings and functorial homotopy limits and colimits. Prove the Quillen behavior of evaluation, Kan extension, realization and the relevant diagonal functors. Realization invariance uses genuine Reedy-cofibrant diagrams; pointwise tensor and Day convolution have distinct hypotheses.

## Depends on

- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **13.1** Provide projective, injective, and Reedy model structures on suitable diagram categories, with enriched mapping objects and functorial homotopy limits/colimits.

- **13.2** Support pointwise tensor and Day convolution under their respective hypotheses.

- **13.3** establish Quillen behavior of evaluation, Kan extension, realization, and relevant diagonal functors.

- **13.4** Prove homotopy invariance of realization on suitable Reedy cofibrant diagrams and compatibility with products or derived tensor where justified.

- **13.5** Make the required diagram cofibrancy conditions available to consumers.

## Source-specific criteria

### Projective/injective source distinctions

For a small ordinary index J and a cofibrantly generated model category C permitting the small object argument, construct the projective model on C^J with objectwise weak equivalences and fibrations (Riehl, Theorem 12.3.2). For a small V-enriched index J and a cofibrantly generated V-model category C, use the free/evaluation generators and their smallness and acyclicity conditions (Guillou–May, Theorem 4.32). Left Quillen tensoring by the enriched hom objects is a sufficient acyclicity condition; cofibrant hom objects give this in a V-model category. The injective route assumes C combinatorial and J essentially small. Retain the models' generator families and functorial factors, and state the additional conditions for diagram enrichment and tensor, evaluation, restriction and Kan extension on those models.

### Original Reedy latching and matching corners

Let J be a small Reedy category with its actual degree function, direct/inverse subcategories and unique factorization, and let C be an actual model category with the needed diagram limits and colimits. Construct its Reedy model on J-diagrams with objectwise weak equivalences, latching-corner cofibrations and matching-corner fibrations. Retain the chosen latching and matching cones, their maps, functorial factors and comparison naturalities. For enriched or generalized Reedy variants state their extra equivariance and freeness hypotheses separately.

### Reedy realization and actual bar cofibrancy

For a compatible simplicial/topological model enrichment and the constructed Reedy simplicial-diagram model, prove realization is left Quillen and homotopy invariant on actual Reedy-cofibrant diagrams. Retain the tensor/cotensor adjunction and every latching map. Under the source cofibrancy, flatness and monoidal-realization hypotheses, construct the natural product or derived-tensor comparison and prove its weak-equivalence/coherence statements. Supply the actual latching-cell producers for the bar and operad diagrams used downstream; unrelated diagram cofibrancy is not silently assumed.

### Distinct pointwise and Day tensor source conditions

Let V be a cosmos, meaning a complete and cocomplete closed symmetric monoidal category, and let J be a small symmetric monoidal V-category. On V-functors F,G : J → V, Day convolution is

(F ⋆ G)(j) = ∫^{a,b∈J} J(a ⊗ b,j) ⊗ F(a) ⊗ G(b),

with unit J(𝟙_J,−). Its monoidal coherence, left Kan extension description and closed structure are given by Loregian, Propositions 6.2.1 and 6.2.3 and Remark 6.2.4. If V also has a cofibrantly generated monoidal model structure and the enriched projective diagram model exists under the preceding smallness and acyclicity conditions, monoidal compatibility is a separate generator test: Day pushout products of the free generating-cofibration pairs must be cofibrations, and the two mixed generating-trivial pairs must be trivial cofibrations (Hovey, Lemma 4.2.4 and Corollary 4.2.5). Verify the unit replacement law of Definition 4.2.6 as well.

For pointwise tensor, state the closed monoidal diagram structure being used and check its corresponding generator and unit conditions separately. The Day criterion does not assert these pointwise conditions, or the conditions for a subsequent monoidal localization.

### Related source criteria

- See [Enriched and monoidal left Bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [Stable exactness and long exact sequences](stable-exactness.md#source-specific-criteria).

## References

- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999, Lemma 4.2.4, Corollary 4.2.5 and Definition 4.2.6, printed pages 108–109; [readable book copy](https://doi.org/10.1090/surv/063).
- Philip S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003.
- Emily Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf#page=171), Cambridge University Press, 2014, Theorem 12.3.2, printed pages 155–156.
- Bertrand J. Guillou and J. Peter May, [*Enriched model categories and presheaf categories*](https://nyjm.albany.edu/j/2020/26-3p.pdf#page=44), *New York Journal of Mathematics* 26 (2020), 37–91, Section 4.4, Theorem 4.32 and Remarks 4.34–4.35, printed pages 80–81.
- Brian Day, [*On closed categories of functors*](https://doi.org/10.1007/BFb0060438), *Reports of the Midwest Category Seminar IV*, Lecture Notes in Mathematics 137 (1970), 1–38.
- Fosco Loregian, [*(Co)end Calculus*](https://doi.org/10.1017/9781108778657), Cambridge University Press, 2021, Section 6.2, Propositions 6.2.1 and 6.2.3 and Remark 6.2.4, printed pages 165–168; [readable author version](https://arxiv.org/pdf/1501.02503v6#page=183).
