# Derived mapping objects and stable invariants

For a model category with compatible homotopy-function complexes, construct derived mapping spaces with units, composition and both-variable functoriality. Use mapping spectra only when the enrichment supports them. In a stable model category, construct integer shifts and represented homotopy groups and compare these groups with level calculations on suitable Omega spectra. Weak-equivalence detection uses an explicitly specified family of homotopy generators. Naive stable homotopy groups of symmetric spectra require a separate semistability hypothesis where applicable.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Functorial factorization and replacement](functorial-replacements.md)
- [Closed symmetric monoidal stable structure](stable-monoidal-structure.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **3.1** Provide derived mapping spaces, and mapping spectra where the enrichment permits them, with composition, units, functoriality, and replacement invariance.

- **3.2** Supply integer shifts and the corresponding represented homotopy groups.

- **3.3** relate derived mappings to morphisms in the homotopy category and to level calculations on suitable Omega spectra.

- **3.4** State weak-equivalence detection using specified homotopy generators.

- **3.5** For symmetric spectra, give the hypotheses for detection by naive stable homotopy groups, including semistability when necessary.

## Source-specific criteria

### Frames and coherent derived mapping composition

For an actual model category with the generated Q/R above, choose its functorial cosimplicial/simplicial frames; in the simplicial or topological case use the compatible enriched model action. Construct homotopy-function-complex mapping spaces from the same original Q/R maps, with natural composition and units at the derived enrichment level. Relate their components to the original homotopy-category Hom sets, prove replacement invariance with all original morphism naturalities, and identify enriched mapping calculations for cofibrant sources and fibrant targets. Strict enrichment composition is asserted only for a compatible enriched replacement/frame presentation; coherent derived composition is retained in general.

### All shifted homotopy-generator tests

In an ordinary stable model C with derived mapping spaces, fix a small set of cofibrant homotopy generators supplied by a conventional generation/presentability theorem. State explicitly the generator condition in the base and prove its propagation to the original free-spectrum images and all necessary ordinary shifts. A map is a stable weak equivalence exactly when the represented groups from every shifted generator are isomorphisms. Retain the original mapping functions and every integer shift. Do not assume the tensor unit is a generator of an arbitrary monoidal category.

### The symmetric semistability boundary

For symmetric sphere spectra in the pointed simplicial/topological source setting, define the actual naive stable homotopy groups through the original underlying sequential diagram. Prove their comparison with represented stable invariants on the stated semistable class, retaining all source actions and naturality. Under semistability of the required endpoints, the naive-group isomorphism criterion detects stable equivalences. Preserve the one-way integer-to-Omega criterion at arbitrary symmetric endpoints separately; no unrestricted naive converse is asserted for an arbitrary symmetric spectrum or general V,T.

### Almost finite generation and telescope detection

For Hovey's almost finitely generated pointed model and left Quillen coordinate G with right adjoint U, assume sequential colimits preserve finite products and U preserves sequential colimits. Retain the original finite generation and cylinder hypotheses for represented-Hom calculations. Construct the actual iterated replacement and source telescope with all structure maps, units and stage legs. Prove the source stable-equivalence detection and represented-colimit formulas at this stated scope; do not use these formulas for an arbitrary cellular base without those extra assumptions.

### Related source criteria

- See [left bousfield localization](left-bousfield-localization.md#source-specific-criteria).
- See [presentation comparisons](presentation-comparisons.md#source-specific-criteria).
- See [stable monoidal structure](stable-monoidal-structure.md#source-specific-criteria).
- See [stable spectrum models](stable-spectrum-models.md#source-specific-criteria).

## References

- Mark Hovey, *Model Categories*, AMS, 1999.
- Philip S. Hirschhorn, *Model Categories and Their Localizations*, AMS, 2003.
- Mark Hovey, [*Spectra and symmetric spectra in general model categories*](https://arxiv.org/abs/math/0004051v3).
