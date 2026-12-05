# Enriched and monoidal left Bousfield localization

Left Bousfield localization inverts a specified set of maps by testing against local fibrant objects. Cellular and combinatorial hypotheses give two existence theorems. Tensor tests give criteria for preserving monoidal structure, and suspension closure of the local objects detects stability.

## Depends on

- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Diagram model structures and realization](diagram-models-realization.md)

## Expansion

Retain the following mathematical requirements and their distinct source hypotheses.

- **14.1** Construct `L_S V` from a specified family of maps under explicit existence hypotheses, and provide criteria for preserving enrichment, stability, and symmetric monoidal structure.

- **14.2** identify local fibrant objects, local equivalences, and unchanged cofibrations; provide functorial local replacement and the localization universal property for Quillen adjunctions.

- **14.3** Prove monoidal localization from explicit tensor-closure conditions, for example using a suitable set of cofibrant generators.

- **14.4** Include stability criteria using closure under derived shifts.

- **14.5** Derive accessibility and recognition conditions from conventional sufficient hypotheses, and construct the corresponding localized model structure.

## Source-specific criteria

### Cellular and combinatorial existence

Let C be a left proper cellular model category and S a set of maps. The localization L_S C is left proper and cellular on the same category, has the same cofibrations, and has the S-local equivalences as its weak equivalences. A fibrant object in L_S C is fibrant in C and its derived mapping spaces carry each s in S to a weak equivalence by precomposition. Trivial fibrations agree with those in C. Between local fibrant objects the localized weak equivalences are the original weak equivalences. Use the cellular proof with its original generating families and relative smallness, and the functorial local replacement of Definition 4.3.2. The simplicial structure is inherited when C is simplicial. [Hirschhorn, Theorems 3.2.13 and 4.1.1, Proposition 3.3.3, Definition 4.3.2](https://doi.org/10.1090/surv/099)

For a left proper combinatorial model category and a small set of homotopy classes of maps, use Smith's existence theorem. The proof uses an accessible fibrant replacement and cosimplicial resolutions, the accessibility of the local objects and local-equivalence arrows, and the closure of local trivial cofibrations under pushout and transfinite composition. The localization is left proper and combinatorial. For a simplicial source and a set of cofibrations, the original simplicial structure gives the local mapping tests. [Barwick, Proposition 2.2, Lemmas 4.5–4.6 and Theorem 4.7](https://doi.org/10.4310/HHA.2010.v12.n2.a9) [Riehl, Digression 12.3.3, p. 156](https://emilyriehl.github.io/files/cathtpy.pdf)

For the pointed compactly generated weak Hausdorff coefficient model, the Serre model structure carries the pointed disk and cylinder generators from the ordinary topological model. Its cofibrations are closed inclusions. The smallness calculation uses factorization of maps from compact spaces through stages of continuous chains of closed T₁ inclusions. [Hovey, Proposition 2.4.2, Theorem 2.4.25 and Corollary 2.4.26](https://doi.org/10.1090/surv/063)

### Local weak arrows, solution sets and homotopy generators

For the combinatorial source, local-equivalence arrows form an accessibly embedded accessible subcategory of the original arrow category. Choose a regular rank for this inclusion and the original generating-cofibration arrows. A square from a generating cofibration to an arbitrary local-equivalence arrow then factors through a square to one of a small set of local-equivalence arrows. This is the generatorwise solution set used in Smith's recognition argument. The proof of localization gives cobase-change and transfinite-composition closure of the original cofibrations that are local equivalences. The resulting left lifting class is also closed under coproducts and retracts. [Barwick, Lemmas 2.3–2.4 and 4.5–4.6 and Theorem 4.7](https://doi.org/10.4310/HHA.2010.v12.n2.a9)

For the base weak tests, take cofibrant replacements of all domains and codomains of the original generating cofibrations. In a left proper cofibrantly generated model category the derived mapping spaces out of these objects detect weak equivalences at arbitrary arrow endpoints. [Hovey, Proposition 3.2](https://doi.org/10.1016/S0022-4049(00)00172-9)

### Quillen descent and enriched localization

If a left Quillen functor from C takes cofibrant approximations of S to weak equivalences, the same adjunction is Quillen out of L_S C. The identity C → L_S C is initial among such left Quillen functors. For a left proper tractable model category enriched over a tractable monoidal model category V, enriched localization uses the isomorphism test in Ho(V) on the derived V-valued Hom. It is the ordinary localization at pushout products of cofibrant representatives of S with the generating cofibrations of V, and has the corresponding universal property for V-enriched left Quillen functors. [Hirschhorn, Proposition 3.3.18 and Theorem 3.3.19](https://doi.org/10.1090/surv/099) [Barwick, Theorem 4.46](https://doi.org/10.4310/HHA.2010.v12.n2.a9)

### Monoidal localization

Let C be a cofibrantly generated monoidal model category with flat cofibrant objects, let L_S C exist, and choose S as cofibrations between cofibrant objects. White's criterion identifies monoidal left Bousfield localization with the requirement that s tensor K be an S-local equivalence for every s in S and every cofibrant K. If the generating cofibrations of C have cofibrant domains, it suffices to take their domains and codomains as K. Monoidal localization gives the pushout-product and unit axioms and flatness of cofibrant objects in L_S C. When C is left proper and cellular or combinatorial and the generating cofibrations have cofibrant domains, localization at the tensors of S with the generating endpoints gives the smallest monoidal localization inverting S. [White, Definition 4.4, Theorems 4.5–4.6, Definition 4.7 and Proposition 4.8 in the author version](https://arxiv.org/abs/1404.5197v2) [Published chapter](https://doi.org/10.1017/9781108942874.007)

For a proper cellular monoidal stable model category with cofibrant generating-cofibration domains, a stable set S of cofibrations between cofibrant objects gives a monoidal localization precisely when every pushout product of a map in S with a generating cofibration is an S-equivalence. Localizing at those pushout products gives a stable monoidal model inverting S. [Barnes–Roitzheim, Lemmas 6.1 and 6.4](https://doi.org/10.1017/S0017089512000882)

### Stable localization

Let C be an ordinary stable model category and assume L_S C exists. Derived loops preserve the S-local objects. The localized model is stable precisely when ordinary derived suspension also preserves them. Equivalently, the S-local equivalences are closed under derived loops, since they are already closed under suspension. The loop functor of the localization is the restriction, up to natural isomorphism, of derived loops of C to the full subcategory of local objects. The derived identity to the stable localization preserves cofiber sequences. [Barnes–Roitzheim, Definition 4.2, Lemma 4.4 and Proposition 4.6](https://doi.org/10.1017/S0017089512000882) [Hovey, Proposition 6.4.1 and Corollary 6.4.2](https://doi.org/10.1090/surv/063)

### Related source criteria

- See [Weak preservation, replacement choices and accessibility](functorial-replacements.md#source-specific-criteria).
- See [Stable models for general T-spectra](stable-spectrum-models.md#source-specific-criteria).

## References

- Philip S. Hirschhorn, [*Model Categories and Their Localizations*](https://doi.org/10.1090/surv/099), AMS, 2003. [Readable text](https://doi.org/10.1090/surv/099) [2018 errata](https://math.mit.edu/~psh/MCATL-errata-2018-08-01.pdf)
- Clark Barwick, [*On left and right model categories and left and right Bousfield localizations*](https://doi.org/10.4310/HHA.2010.v12.n2.a9), *Homology, Homotopy and Applications* 12 (2010), 245–320.
- Emily Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Digression 12.3.3.
- David White, [*Monoidal Bousfield Localizations and Algebras over Operads*](https://doi.org/10.1017/9781108942874.007), in *Equivariant Topology and Derived Algebra*, Cambridge University Press, 2021, 180–240. The cited locators are in the [fixed author version](https://arxiv.org/abs/1404.5197v2).
- David Barnes and Constanze Roitzheim, [*Stable left and right Bousfield localisations*](https://doi.org/10.1017/S0017089512000882), *Glasgow Mathematical Journal* 56 (2014), 13–42. [Readable published text](https://eprints.gla.ac.uk/79976/1/79976.pdf)
- Mark Hovey, [*Model Categories*](https://doi.org/10.1090/surv/063), AMS, 1999. [Readable text](https://doi.org/10.1090/surv/063)
