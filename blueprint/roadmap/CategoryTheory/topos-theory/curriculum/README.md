# Topos theory: a graduate reading guide

This guide orders a graduate elective on elementary and Grothendieck toposes. It links the
field's pages on [elementary toposes](../elementary-toposes/README.md) and the Mathlib
declarations that state the ingredients. It is an exposition: it states no result of its own and
counts toward no total.

## Before you start

- The [sites and sheaves guide](../../sites-and-sheaves/curriculum/README.md), steps 1–6.
- The [monoidal categories guide](../../monoidal-categories/curriculum/README.md), step 5 on
  closed monoidal structure.
- Subobjects and monomorphisms, and [limits](../../limits-and-colimits/README.md).

## Hypotheses and conventions

- **Elementary topos.** A category with finite limits that is cartesian closed and has a subobject
  classifier ([definition](../elementary-toposes/is-topos.md)). Cartesian closure is stated as a
  closed monoidal structure on the cartesian monoidal structure
  ([CategoryTheory.CartesianMonoidalCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L97 "CategoryTheory.CartesianMonoidalCategory") with [CategoryTheory.MonoidalClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L46 "CategoryTheory.MonoidalClosed")). Finite
  colimits follow from the axioms and are not assumed.
- **Grothendieck topos.** A category equivalent to sheaves of sets on a small site. Every
  Grothendieck topos is an elementary topos. The converse fails, for example for finite sets. The
  sheaf topos on a site that is only essentially small needs a choice of universe for the values
  of its sheaves.
- **Internal logic.** The internal logic of a topos is intuitionistic in general. It is Boolean
  exactly when the subobject classifier is an internal Boolean algebra. Statements in this guide
  are external unless they say otherwise.
- Elementary-topos statements are first-order in the category. Grothendieck-topos statements
  carry the size hypotheses of the sites guide.

## Reading order

1. **Subobject classifiers.** See [CategoryTheory.Subobject.Classifier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/Classifier/Defs.lean#L79 "CategoryTheory.Subobject.Classifier") and the property
   [CategoryTheory.HasSubobjectClassifier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/Classifier/Defs.lean#L142 "CategoryTheory.HasSubobjectClassifier"). Read Leinster, *An informal introduction to topos
   theory*, §1.
2. **Presheaf toposes.** In a presheaf category, the presheaf of sieves classifies subobjects
   ([CategoryTheory.Presheaf.classifier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Topos/Sheaf.lean#L116 "CategoryTheory.Presheaf.classifier"), [CategoryTheory.Presheaf.isPullback_χ_truth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Topos/Sheaf.lean#L80 "CategoryTheory.Presheaf.isPullback_χ_truth")).
   Read the Stacks Project, Sites and Sheaves §7.15 (Topoi).
3. **Sheaf toposes.** Closed sieves form the sheaf [CategoryTheory.Sheaf.Ω](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Topos/Sheaf.lean#L154 "CategoryTheory.Sheaf.Ω"), which classifies
   subsheaves ([CategoryTheory.Sheaf.classifier](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Topos/Sheaf.lean#L217 "CategoryTheory.Sheaf.classifier")).
4. **Elementary toposes.** Read the field's [definition](../elementary-toposes/is-topos.md) and
   [the fundamental theorem of topos theory](../elementary-toposes/fundamental-topos-theory.md):
   every slice of a topos is a topos. Locally cartesian closed structure, which the theorem
   implies, is stated through exponentiable morphisms ([CategoryTheory.ExponentiableMorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LocallyCartesianClosed/ExponentiableMorphism.lean#L42 "CategoryTheory.ExponentiableMorphism")).
5. **Toposes and set theory, geometry, algebra.** Read Leinster §§2–4: well-pointed toposes and
   ETCS, sheaves as generalized spaces, classifying toposes.
6. **Geometric morphisms and points.** Read Stacks §7.15 (topoi), §7.29 (morphisms of topoi)
   and §7.32 (points).
   - A morphism of sites, which is a continuous functor ([CategoryTheory.Functor.IsContinuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Continuous.lean#L193 "CategoryTheory.Functor.IsContinuous"))
     whose sheaf pullback is exact (Stacks Definition 00X1), induces a morphism of topoi in the
     opposite direction.
   - A cocontinuous functor ([CategoryTheory.Functor.IsCocontinuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CoverLifting.lean#L72 "CategoryTheory.Functor.IsCocontinuous")) induces one in the same
     direction (Stacks Lemma 00XO, §7.21).
   - A point of a site is [CategoryTheory.GrothendieckTopology.Point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Basic.lean#L69 "CategoryTheory.GrothendieckTopology.Point").

## Examples and exercises

- Show that in `Set` the two-element set classifies subobjects, and compute the classifying map
  of a subset.
- For a monoid `M`, show that the right ideals of `M` form the subobject classifier of the topos
  of right `M`-sets.
- In sheaves on a topological space `X`, identify the subobject classifier on an open `U` with
  the set of open subsets of `U`, and show that the topos is Boolean when `X` is discrete.
- Show that finite sets form an elementary topos that is not a Grothendieck topos.
- Show that a slice of a presheaf topos `[Cᵒᵖ, Set]/P` is equivalent to presheaves on the category
  of elements of `P`.

## Scope

- **Not covered.** Lawvere–Tierney topologies, the internal language, classifying toposes and
  Diaconescu's theorem appear only as orientation in Leinster §§2–4. Kripke–Joyal semantics is
  outside that source and this guide. None of these get pages here.
- **Not covered.** ∞-topoi, which belong to the ∞-categorical material of the
  [higher categories guide](../../higher-categories/curriculum/README.md), as pointers only.
- **Owned elsewhere.** Étale toposes of schemes belong to
  [algebraic geometry](../../../AlgebraicGeometry/grothendieck-topologies/README.md).

## Sources

- T. Leinster, *An informal introduction to topos theory*, arXiv:1012.5647, §§1–4.
- The Stacks Project (version ed88ff78), Chapter "Sites and Sheaves" (Tag 00UZ), §§7.14, 7.15,
  7.21, 7.29, 7.32 (Definition 00X1, Lemma 00XO).
