# MathlibExt

`MathlibExt` contains reusable, fully proved mathematics that is not yet in
Mathlib.

Follow Mathlib's subject taxonomy, naming, namespace, documentation, and
import style. Keep imports narrow and put tests, benchmarks, negative examples,
and diagnostics in `MathlibExtTest`.

Every module must be free of `sorry`, `sorryAx`, `admit`, custom axioms, and
`native_decide`. It may use only Lean's standard logical axioms and must not
import another project library.

## Homological-algebra development

The mathematical reading tree separates complexes, resolutions and derived functors,
homotopy/derived categories, and spectral sequences. Existing interfaces supply cycles,
homology representatives, natural comparisons, tensor/Hom, Ext/Tor boundaries, inverse
systems, and sheaf/diagram methods. Their mathematical pages and public source links
identify the established constructions; the guide scopes below organize their extensions.

The full development program includes unbounded K-projective/K-injective/K-flat models,
derived balanced tensor and tensor–Hom, higher extensions and truncation obstructions,
filtered convergence, derived inverse systems and completion, coherent transport, and
sheaf/diagram derivation. The homology-theory continuation covers DG bar–cobar, derived
Hochschild/Morita/excision, mixed/negative/periodic cyclic theory, Hodge/Harrison,
cotangent/deformation, and projective-Lie CE/ideal filtrations.

Each construction retains its actual maps, naturality, identity/composition laws and
computation hypotheses. Bounded and unbounded, integral and rational, ordinary and derived,
left and right coefficient, and finite-projective versus arbitrary-projective branches
are kept distinct. Independent scalar, coefficient, object, morphism and index universes
are implementation requirements, recorded in the existing per-article implementation
notes instead of the mathematical wiki. Nonzero, nonsplit, sign-sensitive and nonflat
coefficient examples validate those interfaces within their hypotheses.

- [Coherent derived comparisons](../blueprint/roadmap/CategoryTheory/homological-algebra/homotopy-and-derived-categories/coherent-derived-comparisons.md)
- [Derived balanced tensor hom](../blueprint/roadmap/CategoryTheory/homological-algebra/complexes-and-homology/derived-balanced-tensor-hom.md)
- [Filtered convergence comparisons](../blueprint/roadmap/CategoryTheory/homological-algebra/spectral-sequences/filtered-convergence-comparisons.md)
- [Higher extensions and truncation methods](../blueprint/roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/higher-extensions-and-truncation-methods.md)
- [Derived inverse systems and completion](../blueprint/roadmap/CategoryTheory/homological-algebra/resolutions-and-derived-functors/derived-inverse-systems-and-completion.md)
- [Derived sheaf and diagram methods](../blueprint/roadmap/CategoryTheory/sites-and-sheaves/derived-sheaf-and-diagram-methods.md)
- [Unbounded resolution methods](../blueprint/roadmap/CategoryTheory/homological-algebra/homotopy-and-derived-categories/unbounded-resolution-methods.md)
- [Cotangent complexes and deformation obstructions](../blueprint/roadmap/RingTheory/algebras-and-differentials/cotangent-and-deformation-methods.md)
- [Derived Hochschild homology, Morita invariance, and excision](../blueprint/roadmap/CategoryTheory/homological-algebra/complexes-and-homology/derived-hochschild-morita-excision.md)
- [DG twisting cochains and bar–cobar comparison](../blueprint/roadmap/CategoryTheory/homological-algebra/homotopy-and-derived-categories/dg-twisting-and-bar-cobar.md)
- [Lie coefficients and ideal filtrations](../blueprint/roadmap/Algebra/nonassociative-algebras/lie-coefficient-and-ideal-filtration-methods.md)
- [Mixed complexes, Connes maps, and cyclic totalizations](../blueprint/roadmap/CategoryTheory/homological-algebra/complexes-and-homology/mixed-complexes/cyclic-totalization-methods.md)
- [Shuffle operations, Hodge pieces, and Harrison comparison](../blueprint/roadmap/CategoryTheory/homological-algebra/complexes-and-homology/shuffle-hodge-harrison-methods.md)
