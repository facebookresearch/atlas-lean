# The chosen symmetric-spectrum localization is stable

The infinity-category Sp_U obtained by localizing U-small simplicial symmetric spectra at the HSS stable equivalences is stable. The zero, pullback/pushout and loop/suspension diagrams are the derived diagrams of that same model.

## Proof sketch

Levelwise geometric realization and then prolongation along
$n\mapsto\mathbb{R}^n$ are strong symmetric monoidal left Quillen
equivalences to topological symmetric spectra and then to orthogonal
spectra. On cofibrant objects these functors preserve weak equivalences
and descend to symmetric monoidal equivalences for the derived smash.
Nikolaus–Scholze identify the stable localization of orthogonal spectra,
with this derived smash, with the infinity-category of spectra.
Realization and prolongation carry the sphere units to the corresponding
sphere units, so the localized symmetric sphere goes to $\mathbb{S}$.
The simplicial nerve on stably bifibrant objects represents
localization at the stable equivalences. The target is stable by
Corollary 1.4.2.17 applied to the infinity-category of spaces. The
published stabilization description preceding Gepner–Groth–Nikolaus
Corollary 4-10 gives this for a presentable infinity-category. The
strict zero is bifibrant and represents the
zero object. Finite homotopy limits and colimits computed in the
stable model represent the corresponding infinity-categorical
diagrams, so the pullback–pushout condition and the inverse loop
and suspension equivalences are conditions on those derived diagrams.

## Depends on

- [The category of spectra](../../spectra.md)
- [Complete and cocomplete category context](../../../../homotopical-algebra/model-category-development/model-and-enriched-tensor-foundations/complete-and-cocomplete-category-context.md)
- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Loop inversion implies stability](../../../../../CategoryTheory/higher-categories/stable-infinity-categories/loop-inversion-stability-criterion.md)
- [The circle models intrinsic suspension and loops](circle-models-intrinsic-suspension-and-loops.md)
- [Circle unit and counit in the chosen stable localization](chosen-spectrum-circle-unit-and-counit-equivalences.md)
- [Full diagram localization of a complete model category](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/model-category-full-diagram-localization.md)
- [Derived direct colimits compute infinity-colimits](../../../../homotopical-algebra/model-category-development/direct-diagrams-and-localization/direct-derived-colimit-is-infinity-colimit.md)

## Expansion

Compare the stable symmetric-spectrum localization with spectrum
objects in spaces. A direct calculation in the model uses finite
diagram localization and the actual circle tensor–cotensor unit
and counit to verify the loop-inversion criterion.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Example 1.2.4 and Corollary 2.2.4 for the sphere unit; Theorem 3.4.4, Theorem 3.1.14 and the free circle inverse of Example 3.1.10.
- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), corrected author edition 30 July 2026 — [published source](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Proposition 7.7.4 and its dual for limits and colimits, Theorems 7.7.9 and 7.9.8 and Remark 7.9.10.
- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge, 2022 — [published source](https://emilyriehl.github.io/files/elements.pdf), Theorem 4.4.12(v), pointed finite-limit loop inversion.

- Jacob Lurie, *Higher Algebra*, September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Theorem 1.3.4.20 and Propositions 1.3.4.24–1.3.4.25 for localization and model homotopy colimits; Corollary 1.4.2.17 for stability.
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model categories of diagram spectra*](https://doi.org/10.1112/S0024611501012692), *Proc. London Math. Soc.* (3) **82** (2001), 441–512, §19, Theorem 19.3 for realization, Example 4.4, Proposition 3.3 and Theorem 10.4 for orthogonal prolongation, and Proposition 3.2 and Lemma 10.3 for the sphere.
- T. Nikolaus and P. Scholze, [*On topological cyclic homology*](https://doi.org/10.1007/s11511-018-0167-8), *Acta Math.* **221** (2018), 203–409, §II.2 after Definition II.2.1 for the usual category of spectra and its smash unit, and Proposition A.5 and Theorem A.7(6) for the symmetric monoidal localization on cofibrant objects.
- D. Gepner, M. Groth and T. Nikolaus, [*Universality of multiplicative infinite loop space machines*](https://doi.org/10.2140/agt.2015.15.3107), *Algebr. Geom. Topol.* **15** (2015), 3107–3153, §4 immediately before Corollary 4-10, p. 3127: stabilization of a presentable infinity-category is its category of spectrum objects; apply this to the infinity-category of spaces.
