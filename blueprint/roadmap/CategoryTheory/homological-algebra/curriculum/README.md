# Homological algebra: a graduate reading guide

This guide follows the pages in this field and in the [Homological Algebra subject](../../../HomologicalAlgebra/README.md),
with the Mathlib declarations behind them. It runs from complexes and derived functors in
that subject to homotopy and derived categories and spectral sequences in this field. It adds no result pages. Applications to commutative algebra,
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
   (Definition 0109), then
   [complexes and homology](../../../HomologicalAlgebra/complexes-and-homology/README.md) folder.
2. **Complexes and the long exact sequence.** See [HomologicalComplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologicalComplex.lean#L59 "HomologicalComplex"),
   [HomologicalComplex.homology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/ShortComplex/HomologicalComplex.lean#L122 "HomologicalComplex.homology") and the long exact sequence
   ([HomologicalComplex.HomologySequence.composableArrows₃_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomologySequence.lean#L124 "HomologicalComplex.HomologySequence.composableArrows₃_exact")). The Homological Algebra subject states
   [the six-term segments of the long exact homology sequence](../../../HomologicalAlgebra/complexes-and-homology/long-exact-homology-sequence.md)
   and [the middle-term quasi-isomorphism for short exact complexes](../../../HomologicalAlgebra/complexes-and-homology/quasi-iso.md).
3. **Homotopy and mapping cones.** See [HomotopyCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory.lean#L48 "HomotopyCategory"), [HomotopyCategory.quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory.lean#L66 "HomotopyCategory.quotient") and
   [CochainComplex.mappingCone](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/HomotopyCategory/MappingCone.lean#L56 "CochainComplex.mappingCone"). Field pages:
   [homotopy equivalence of complexes](../homotopy-and-derived-categories/chain-homotopy-equivalence.md)
   and [homology of a mapping cone with zero source](../../../HomologicalAlgebra/complexes-and-homology/homology-of-a-mapping-cone-with-zero-source/README.md).
4. **Resolutions and derived functors.** See [CategoryTheory.ProjectiveResolution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Projective/Resolution.lean#L40 "CategoryTheory.ProjectiveResolution"),
   [CategoryTheory.InjectiveResolution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Preadditive/Injective/Resolution.lean#L43 "CategoryTheory.InjectiveResolution"), [CategoryTheory.Functor.leftDerived](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/LeftDerived.lean#L104 "CategoryTheory.Functor.leftDerived") and
   [CategoryTheory.Functor.rightDerived](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/RightDerived.lean#L105 "CategoryTheory.Functor.rightDerived"). The Homological Algebra subject's
   [resolutions and derived functors](../../../HomologicalAlgebra/resolutions-and-derived-functors/README.md) folder
   continues with [δ-functors](../../../HomologicalAlgebra/resolutions-and-derived-functors/homological-and-cohomological-functors/README.md),
   [universal δ-functors](../../../HomologicalAlgebra/resolutions-and-derived-functors/universal-functors/README.md),
   [effaceable δ-functors](../../../HomologicalAlgebra/resolutions-and-derived-functors/effaceable-functors/README.md),
   and [additivity of derived functors](../../../HomologicalAlgebra/resolutions-and-derived-functors/additivity-of-derived-functors/README.md).
5. **Ext and extensions.** See [CategoryTheory.Abelian.Ext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/Basic.lean#L117 "CategoryTheory.Abelian.Ext") and the long exact sequence
   [CategoryTheory.Abelian.Ext.covariantSequence_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean#L147 "CategoryTheory.Abelian.Ext.covariantSequence_exact"). See
   [classification of short exact extensions by Ext¹](../../../HomologicalAlgebra/resolutions-and-derived-functors/classification-of-short-exact-extensions-by-ext/README.md),
   [Ext¹ from a projective presentation](../../../HomologicalAlgebra/resolutions-and-derived-functors/ext-from-a-projective-presentation/README.md),
   [projective linear Ext and derived-category Ext](../../../HomologicalAlgebra/resolutions-and-derived-functors/projective-linear-ext-and-derived-category-ext/README.md).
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
  [condensed mathematics guide](../../../CondensedMathematics/foundations/curriculum/README.md).

## Sources

- The Stacks Project (version ed88ff78), Chapter "Homological Algebra" (Tag 00ZU), §§12.5, 12.13,
  12.14, 12.18, 12.20 (Definitions 0109, 011N, 011O). Chapter "Derived Categories" (Tag 05QI),
  §§13.2, 13.5, 13.8, 13.11, 13.14–13.18, 13.27 (Definitions 05RU, 06XQ, 06XT).
- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, AMS, 2015, §§1.3–1.7
  (abelian categories, projective objects, higher Ext).
