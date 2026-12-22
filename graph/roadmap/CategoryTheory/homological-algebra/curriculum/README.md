# Homological algebra: a graduate reading guide

This guide is a reading order through the existing homological algebra pages of this field and
the Mathlib declarations behind them. It runs from complexes to derived functors, derived
categories and spectral sequences. It adds no result pages. Applications to commutative algebra,
such as Tor and Ext over rings, regular sequences and Koszul resolutions of ideals, are owned and
written by the commutative algebra pages, and this guide only links them. It is an exposition: it
states no result of its own and counts toward no total.

## Before you start

- [Additive and abelian categories](../../additive-and-abelian-categories/README.md): kernels,
  cokernels, exactness, and the Freyd–Mitchell embedding of a small abelian category.
- [Adjunctions](../../adjunctions-and-kan-extensions/README.md), and localization of categories
  at a class of morphisms, for step 6.
- Modules over a ring, for the examples.

## Hypotheses and conventions

- **Ambient category.** Most statements need an abelian category. Some need only a preadditive
  category with the relevant kernels and cokernels (short complexes, homology). Derived functors
  need enough projectives (left) or enough injectives (right). Grothendieck abelian categories
  have enough injectives.
- **Indexing.** Complexes are indexed by a complex shape: homological (`ℕ` or `ℤ`, differential
  decreasing degree) or cohomological (differential increasing degree). Sign conventions for
  shifts, mapping cones and total complexes vary between sources. Each page states its own.
- **Size.** The derived category is the localization of the homotopy category at
  quasi-isomorphisms. Its Hom-sets need not be small in the original universe, and `Ext` is
  defined only under a smallness hypothesis on the localization.
- Everything here is 1-categorical: triangulated, not stable ∞-categorical. Enhancements (dg or
  stable ∞) are outside this guide.

## Reading order

1. **Short complexes, homology and diagram lemmas.** See [CategoryTheory.ShortComplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Basic.lean#L33 "CategoryTheory.ShortComplex"),
   [CategoryTheory.ShortComplex.homology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/Homology.lean#L376 "CategoryTheory.ShortComplex.homology") and the snake lemma
   ([CategoryTheory.ShortComplex.SnakeInput](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/SnakeLemma.lean#L63 "CategoryTheory.ShortComplex.SnakeInput")). Read Stacks Homological Algebra §§12.5 and 12.13
   (Definition 0109), then the field's
   [complexes and homology](../complexes-and-homology/README.md) folder.
2. **Complexes and the long exact sequence.** See [HomologicalComplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L59 "HomologicalComplex"),
   [HomologicalComplex.homology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean#L122 "HomologicalComplex.homology") and the long exact sequence
   ([HomologicalComplex.HomologySequence.composableArrows₃_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologySequence.lean#L124 "HomologicalComplex.HomologySequence.composableArrows₃_exact")). The field states
   [the six-term segments of the long exact homology sequence](../complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)
   and [the middle-term quasi-isomorphism for short exact complexes](../complexes-and-homology/short-complexes-and-their-homology/quasi-iso.md).
3. **Homotopy and mapping cones.** See [HomotopyCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory.lean#L48 "HomotopyCategory"), [HomotopyCategory.quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory.lean#L66 "HomotopyCategory.quotient") and
   [CochainComplex.mappingCone](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/MappingCone.lean#L56 "CochainComplex.mappingCone"). Field pages:
   [homotopy equivalence of complexes](../homotopy-and-derived-categories/homotopy-category-of-complexes/chain-homotopy-equivalence.md)
   and [homology of a mapping cone with zero source](../complexes-and-homology/homotopies-and-cones-of-chain-maps/homology-of-a-mapping-cone-with-zero-source/README.md).
4. **Resolutions and derived functors.** See [CategoryTheory.ProjectiveResolution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Projective/Resolution.lean#L40 "CategoryTheory.ProjectiveResolution"),
   [CategoryTheory.InjectiveResolution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Injective/Resolution.lean#L43 "CategoryTheory.InjectiveResolution"), [CategoryTheory.Functor.leftDerived](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/LeftDerived.lean#L104 "CategoryTheory.Functor.leftDerived") and
   [CategoryTheory.Functor.rightDerived](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/RightDerived.lean#L105 "CategoryTheory.Functor.rightDerived"). The field's
   [resolutions and derived functors](../resolutions-and-derived-functors/README.md) folder
   continues with [δ-functors](../resolutions-and-derived-functors/delta-functors/homological-and-cohomological-functors/README.md),
   [universal δ-functors](../resolutions-and-derived-functors/delta-functors/universal-functors/README.md),
   [effaceable δ-functors](../resolutions-and-derived-functors/delta-functors/effaceable-functors/README.md),
   and [additivity of derived functors](../additivity-of-derived-functors/README.md).
5. **Ext and extensions.** See [CategoryTheory.Abelian.Ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean#L117 "CategoryTheory.Abelian.Ext") and the long exact sequence
   [CategoryTheory.Abelian.Ext.covariantSequence_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean#L147 "CategoryTheory.Abelian.Ext.covariantSequence_exact"). Field pages:
   [classification of short exact extensions by Ext¹](../resolutions-and-derived-functors/ext-and-tor/classification-of-short-exact-extensions-by-ext/README.md),
   [Ext¹ from a projective presentation](../resolutions-and-derived-functors/ext-and-tor/ext-from-a-projective-presentation/README.md),
   [projective linear Ext and derived-category Ext](../resolutions-and-derived-functors/ext-and-tor/projective-linear-ext-and-derived-category-ext/README.md).
   Read Stacks Derived Categories §13.27 (Definitions 06XQ, 06XT).
6. **Triangulated and derived categories.** See [CategoryTheory.Pretriangulated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Pretriangulated.lean#L66 "CategoryTheory.Pretriangulated"),
   [CategoryTheory.IsTriangulated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/Triangulated.lean#L298 "CategoryTheory.IsTriangulated"), [DerivedCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Basic.lean#L86 "DerivedCategory") with its localization functor
   [DerivedCategory.Q](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Basic.lean#L94 "DerivedCategory.Q"), the localization predicate [CategoryTheory.Functor.IsLocalization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Localization/Predicate.lean#L50 "CategoryTheory.Functor.IsLocalization"),
   and t-structures ([CategoryTheory.Triangulated.TStructure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Triangulated/TStructure/Basic.lean#L53 "CategoryTheory.Triangulated.TStructure")). Read Stacks Derived Categories
   §§13.2, 13.5, 13.8, 13.11 (Definition 05RU) and §§13.14–13.18 for derived functors in general.
7. **Spectral sequences.** See [CategoryTheory.SpectralSequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralSequence/Basic.lean#L35 "CategoryTheory.SpectralSequence") and spectral objects
   ([CategoryTheory.Abelian.SpectralObject](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralObject/Basic.lean#L40 "CategoryTheory.Abelian.SpectralObject")), with Stacks Homological Algebra §12.20
   (Definitions 011N, 011O). The field's
   [spectral sequences](../spectral-sequences/README.md) folder builds the spectral object of a
   partial-total filtration, starting from the
   [spectral-sequence core for an increasing homological filtration](../spectral-sequences/core-e-increasing-homological-nat.md).
8. **Applications elsewhere.** Sheaf cohomology on a site ([CategoryTheory.Sheaf.H](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H")) is in the
   [sites and sheaves guide](../../sites-and-sheaves/curriculum/README.md). Group cohomology is in
   [representation theory](../../../RepresentationTheory/group-cohomology/README.md). Module
   theory is in [modules](../../../RingTheory/modules/README.md).

## Development milestones

These milestones organize extensions and consolidation of the existing APIs. They are
planning goals for general homological algebra, with the hypotheses of each comparison
stated explicitly when it becomes a declaration.

| Area | Next coherent mathematical scope | Existing reading path |
| --- | --- | --- |
| Derived comparisons and coefficients | Connect resolution, smart-cut and connecting-map comparisons through identity, composition and arbitrary coefficient maps; retain the original objects and signs. | [Coherent comparisons](../homotopy-and-derived-categories/coherent-derived-comparisons.md) |
| Unbounded resolution methods | Close the remaining replacement-existence and interface gaps under explicit ambient hypotheses, then reuse K-injective and K-projective homotopy-class criteria for model comparison. | [Unbounded models](../homotopy-and-derived-categories/unbounded-resolution-methods.md) |
| Inverse systems | Extend the actual limit and degree-one Roos quotient comparisons through refinements and coefficient changes; state the product, indexing and convergence conditions of further derived-limit computations. | [Inverse systems and completion](../resolutions-and-derived-functors/derived-inverse-systems-and-completion.md) |
| Cyclic homology | Consolidate mixed-complex and Connes comparison maps, coefficient naturality and SBI connecting maps, then extend the Morita and excision computations under their stated hypotheses. | [Derived Hochschild and cyclic methods](../complexes-and-homology/derived-hochschild-morita-excision.md) |
| Chevalley–Eilenberg homology | Connect exterior boundary and coefficient-action APIs with comparison maps and resolution computations for Lie homology. | [Complexes and homology](../complexes-and-homology/README.md) |
| Hypercohomology and convergence | Compute the pages of the original spectral sequences, identify their abutments with the actual homology filtration, and make support, completeness and replacement hypotheses explicit. | [Convergence comparisons](../spectral-sequences/filtered-convergence-comparisons.md) and [sheaf cohomology](../../sites-and-sheaves/curriculum/README.md) |

The existing high-level pages provide the starting nodes for decomposition. Their
prerequisites and expansion markers remain in place. Formalization status comes from
checked Lean on `main` and the normal graph synchronization; these reading priorities
carry no additional statement or proof status.

### Public source drafts recorded on 18 December 2026

The following publications supply source interfaces for the milestones above. Each is a
public draft with native validation pending at the recorded head.

| Publication | Source scope | Recorded head | Stage |
| --- | --- | --- | --- |
| [#58333](https://github.com/facebookresearch/atlas-lean/pull/58333) | Local smart-interval coefficient comparisons, one-sided support conditions and cut refinements. | [b0649ca](https://github.com/facebookresearch/atlas-lean/commit/b0649ca665bcf6e01f0b12471e6554874d5f2b49) | Draft; native checks pending |
| [#58405](https://github.com/facebookresearch/atlas-lean/pull/58405) | Smart-cut interchange at all integer endpoints, homology models and coefficient hexagons and cubes. | [e47ffac](https://github.com/facebookresearch/atlas-lean/commit/e47ffacb8f3f4588f842635fdcc5b32529ccb686) | Draft; native checks pending |
| [#58419](https://github.com/facebookresearch/atlas-lean/pull/58419) | Finite Roos refinement homotopies, transitivity and additive-functor and coefficient coherence on the original limits and quotients. | [b7f0321](https://github.com/facebookresearch/atlas-lean/commit/b7f0321f846cb3a362adf6187b31bbe39c663c82) | Draft; native checks pending |
| [#58425](https://github.com/facebookresearch/atlas-lean/pull/58425) | Bijective reindexing of product, quotient, tensor and kernel coordinates. | [eb114f8](https://github.com/facebookresearch/atlas-lean/commit/eb114f8838b07b9328538f06be678f2aaf95bfd9) | Draft; native checks pending |
| [#58431](https://github.com/facebookresearch/atlas-lean/pull/58431) | Refinement and recovery with a fixed original target. | [357e79d](https://github.com/facebookresearch/atlas-lean/commit/357e79d58371dba5cefd69f6675a7f2dab32b3bd) | Draft; native checks pending |
| [#58435](https://github.com/facebookresearch/atlas-lean/pull/58435) | Positive-period finite folds, intertwining maps and original sequential kernels. | [f737b74](https://github.com/facebookresearch/atlas-lean/commit/f737b74f8dd8cc4020dbab26467f3f240098d4b1) | Draft; native checks pending |
| [#58441](https://github.com/facebookresearch/atlas-lean/pull/58441) | Simultaneous kernels and quotient layers, with coefficient maps and reindexing. | [ab851d9](https://github.com/facebookresearch/atlas-lean/commit/ab851d9d0c0d2c9e27422b232b091b80441911e5) | Draft; native checks pending |

The earlier roadmap from [#13776](https://github.com/facebookresearch/atlas-lean/pull/13776),
which incorporated [#13777](https://github.com/facebookresearch/atlas-lean/pull/13777),
remains the reading structure. This dated source record preserves its pages and article
identities.

## Examples and exercises

- Prove the five lemma from the snake lemma, and the snake lemma by element-free refinements.
- Show that a short exact sequence of complexes that splits in each degree gives a distinguished
  triangle in the homotopy category.
- Compute `Ext^i_ℤ(ℤ/m, ℤ/n)` from the resolution `0 → ℤ → ℤ → ℤ/m → 0`.
- Show that an additive functor that is exact sends quasi-isomorphisms to quasi-isomorphisms and
  so induces a functor on derived categories.
- For a double complex with exact rows, show that the total complex is acyclic when the double
  complex is bounded in the first quadrant, and give an unbounded counterexample.

## Scope

- **Owned elsewhere.** Tor and Ext over commutative rings, Koszul complexes of regular sequences,
  depth and homological dimension of rings belong to the commutative algebra pages. This guide
  adds no algebra leaves.
- **Not covered.** Model-categorical and dg-enhanced homological algebra
  ([homotopical algebra](../../../Topology/homotopical-algebra/README.md)), and stable
  ∞-categories, are pointers only.
- **Owned elsewhere.** Derived categories of condensed or solid abelian groups are in the
  [condensed mathematics guide](../../condensed-mathematics/curriculum/README.md).

## Sources

- The Stacks Project (version ed88ff78), Chapter "Homological Algebra" (Tag 00ZU), §§12.5, 12.13,
  12.14, 12.18, 12.20 (Definitions 0109, 011N, 011O). Chapter "Derived Categories" (Tag 05QI),
  §§13.2, 13.5, 13.8, 13.11, 13.14–13.18, 13.27 (Definitions 05RU, 06XQ, 06XT).
- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS, 2015, §§1.3–1.7
  (abelian categories, projective objects, higher Ext).
