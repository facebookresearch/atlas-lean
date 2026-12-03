# Synthetic geometry: categorical foundations

This extraction adapts the Apache 2.0 `SyntheticGeometry` formalization by
@toskua. It places general categorical results in `MathlibExt/CategoryTheory`
with consumer tests in the corresponding `MathlibExtTest` directories.
The original copyright notices and source module attribution are retained.

The port uses Lean and Mathlib 4.36. Its constructions use Mathlib's categories,
slice functors, chosen pullbacks, exponentiable morphisms and representability
structures. The migrated development has no dependency on the original project.

## Source modules

Paths below are relative to `SyntheticGeometry/CategoryTheory` in the source
and `MathlibExt/CategoryTheory` in ATLAS. Each destination has the same path.

| Module | Mathematical interface |
| --- | --- |
| `Adjunction/MateUniqueness.lean` | Iterated mates and uniqueness of composite right adjoints |
| `Adjunction/DependentBeckChevalley.lean` | Left base change, chosen pullback squares and dependent-product mates |
| `Adjunction/CanonicalPullbackSquareCoherence.lean` | Projection, identity and composition laws for chosen pullback squares |
| `Adjunction/PullbackAssociativityCoherence.lean` | Comparison of equal base maps and associativity of pullback compositors |
| `Comma/Over/OverPostFiniteProducts.lean` | Fixed-base pullback preservation, slice products and constant-object comparisons |
| `Limits/PreservesPullbacksOverMonoBaseChange.lean` | Descent of pullback preservation along a monomorphism |
| `Yoneda/GeneralizedElements.lean` | Generalized pullback elements and prescribed restrictions for pullbacks and equalizers |
| `Yoneda/RepresentableBy.lean` | Transport of representability and detection of natural transformations by the universal element |

Duplicate unbased product and equalizer constructions were omitted:
Mathlib already provides `CartesianMonoidalCategory.homEquivToProd` and
`Fork.IsLimit.homIso`. The existing ATLAS
`MathlibExt/CategoryTheory/Limits/Shapes/IteratedProducts.lean` remains the owner
of its iterated-product API.

Equal-arrow pullback components reuse Mathlib's `pullback.congrHom` inside the
slice comparison. Second-projection equations for slice morphisms and canonical
pullback compositors use the existing `Over.w` and its reassociated form.

## Assumptions and separation

Each statement uses the structures its proof needs:

- Mates permit four categories with independent object and morphism universes.
- Slice pullback coherence uses only pullbacks along the indicated arrows.
  Contravariant squares require commutativity; left Beck--Chevalley and
  dependent-product invertibility require a Cartesian square. Vertical pullback
  choices remain explicit, and dependent products use the two specified
  exponentiable arrows without assuming all slices are closed.
- Slice postcomposition requires pullback preservation over the specified base;
  it does not require preservation of unrelated pullbacks.
- Monic base change uses only the indicated source pullback for a single
  cospan. Its fixed-base form needs source pullbacks over the smaller base.
  Neither target pullbacks nor monicity of the image base map are required.
- Generalized-element restrictions require the particular pullback or
  equalizer. The restriction arrow is arbitrary, including nonmonic arrows.
- Representability transport and extensionality allow the presheaf value
  universe to differ from the category's morphism universe.

The production import closure contains general Mathlib category theory and
these ATLAS modules. It chooses no concrete site, topology, scalar ring,
infinitesimal object or analytic realization.

Further extractions keep general category and internal algebra results,
site-independent sheaf and topos results, cohesive and differential-cohesive
structures, concrete model instances, and realization comparisons separately
identifiable. A generic result imports no concrete model. Model instances prove
primitive hypotheses; comparison clients connect actual constructed objects
and maps. Additional infinitesimal, analytic and higher assumptions remain
explicit rather than being inferred from cohesion or Cartesian closedness.

## Consumer checks

`Adjunction/PullbackCoherenceTests.lean` checks arbitrary chosen pullbacks,
commuting non-Cartesian squares, pullbacks in a category lacking an unrelated
pullback, the dependent-product inverse comparison and a cancelled three-stage
compositor. `Comma/Over/PostFiniteProductsTests.lean` checks fixed-base product
preservation, monic descent with no target pullback or image-mono premise, and
constant-object naturality. `Yoneda/GeneralizedElementsTests.lean` checks the local limit
assumptions, noninjective restrictions and independent representability
universes. These paths are relative to `MathlibExtTest/CategoryTheory`.

The public dependency references are Mathlib's
[adjunction uniqueness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Unique.lean),
[exponentiable morphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LocallyCartesianClosed/ExponentiableMorphism.lean),
[slice pullbacks](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Pullback.lean),
and [Yoneda interfaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean).
