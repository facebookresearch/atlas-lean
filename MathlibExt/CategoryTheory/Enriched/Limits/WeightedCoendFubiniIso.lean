/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendFubiniRows

/-!
# Fubini for coupled enriched weighted coends

The weight `W` and diagram `F` are arbitrary enriched functors on the tensor
product of two enriched categories. First impose the second-coordinate
weighted relations, including those in each first-coordinate Hom row, and
then impose the first-coordinate relations. The result is canonically
isomorphic to `weightedCoend W F` over the product enrichment.

The comparison uses the ordinary iterated-presentation theorem only after
constructing its data from `W`, `F`, and their full enriched Hom actions.
Both mixed compatibility equations are proved in `WeightedCoendFubiniRows`.
The forward and inverse comparisons preserve the original generators.

## References

* G. M. Kelly, *Basic Concepts of Enriched Category Theory*, Section 3.10.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory Opposite Limits
open scoped MonoidalClosed

universe uV vV uA uB

namespace CategoryTheory.Enriched.weightedCoend

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V]
  [BraidedCategory V] [MonoidalClosed V]
  {A : Type uA} [EnrichedCategory V A]
  {B : Type uB} [EnrichedCategory V B]
  (W : EnrichedFunctor V (A × B)ᵒᵖ V) (F : EnrichedFunctor V (A × B) V)
  [∀ a, HasCoproduct (Fubini.rowRelations W F a)]
  [∀ a, HasCoproduct (Fubini.rowObjects W F a)]
  [∀ a, HasCoequalizer (Fubini.rowLeft W F a) (Fubini.rowRight W F a)]
  [∀ aa, HasCoproduct (Fubini.mixedRelations W F aa)]
  [∀ aa, HasCoproduct (Fubini.mixedObjects W F aa)]
  [∀ aa, HasCoequalizer (Fubini.mixedLeft W F aa) (Fubini.mixedRight W F aa)]

namespace Fubini

/-- The second-coordinate weighted coends at each first-coordinate object. -/
abbrev outerObjects : A → V := fun a => rowCoend W F a

/-- The second-coordinate weighted coends retaining each first-coordinate Hom parameter. -/
abbrev outerRelations : A × A → V := fun aa => mixedCoend W F aa

variable [HasCoproduct (outerObjects W F)] [HasCoproduct (outerRelations W F)]

/-- The first-coordinate weight action on the second-coordinate weighted coends. -/
abbrev outerLeft : (∐ outerRelations W F) ⟶ ∐ outerObjects W F :=
  Sigma.desc fun aa => rowInduced0 W F aa ≫ Sigma.ι (outerObjects W F) aa.1

/-- The first-coordinate diagram action on the second-coordinate weighted coends. -/
abbrev outerRight : (∐ outerRelations W F) ⟶ ∐ outerObjects W F :=
  Sigma.desc fun aa => rowInduced1 W F aa ≫ Sigma.ι (outerObjects W F) aa.2

variable [HasCoequalizer (outerLeft W F) (outerRight W F)]

/-- The iterated weighted-coend presentation with both original coordinate relations. -/
abbrev iteratedCoend := coequalizer (outerLeft W F) (outerRight W F)

/-- The original two-coordinate summand in the iterated presentation. -/
def iteratedGenerator (a : A) (b : B) : summands W F (a, b) ⟶ iteratedCoend W F :=
  rowGenerator W F a b ≫
    (Sigma.ι (outerObjects W F) a ≫ coequalizer.π (outerLeft W F) (outerRight W F))

variable [HasCoproduct (summands W F)] [HasCoproduct (simultaneousRelations W F)]
  [HasCoequalizer (simultaneousLeft W F) (simultaneousRight W F)]

/-- Instantiate the ordinary presentation theorem with the full weighted Hom relations. -/
def presentationIso : iteratedCoend W F ≅ simultaneous W F :=
  @IteratedCoequalizer.fubiniIso V inferInstance A B
    (summands W F) (bRelations W F) (bFace0 W F) (bFace1 W F)
    (aRelations W F)
    (fun p : (A × A) × (B × B) => mixedRelations W F p.1 p.2)
    (fun p => mixedFace0 W F p.1 p.2)
    (fun p => mixedFace1 W F p.1 p.2)
    (aFace0 W F) (aFace1 W F)
    (by change ∀ a, HasCoproduct (rowRelations W F a); infer_instance)
    (by change ∀ a, HasCoproduct (rowObjects W F a); infer_instance)
    (by change ∀ a, HasCoequalizer (rowLeft W F a) (rowRight W F a); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedRelations W F aa); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedObjects W F aa); infer_instance)
    (by change ∀ aa, HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa); infer_instance)
    (fun aa bb => mixed0_condition W F aa bb)
    (fun aa bb => mixed1_condition W F aa bb)
    (by change HasCoproduct (outerRelations W F); infer_instance)
    (by change HasCoproduct (outerObjects W F); infer_instance)
    (by change HasCoequalizer (outerLeft W F) (outerRight W F); infer_instance)
    (by change HasCoproduct (simultaneousRelations W F); infer_instance)
    (by change HasCoproduct (summands W F); infer_instance)
    (by change HasCoequalizer (simultaneousLeft W F) (simultaneousRight W F); infer_instance)

/-- The presentation comparison preserves each original two-coordinate generator. -/
@[reassoc]
theorem presentationIso_hom_generator (a : A) (b : B) :
    iteratedGenerator W F a b ≫ (presentationIso W F).hom = generator W F (a, b) := by
  have h := @IteratedCoequalizer.fubiniIso_generators V inferInstance A B
    (summands W F) (bRelations W F) (bFace0 W F) (bFace1 W F)
    (aRelations W F)
    (fun p : (A × A) × (B × B) => mixedRelations W F p.1 p.2)
    (fun p => mixedFace0 W F p.1 p.2)
    (fun p => mixedFace1 W F p.1 p.2)
    (aFace0 W F) (aFace1 W F)
    (by change ∀ a, HasCoproduct (rowRelations W F a); infer_instance)
    (by change ∀ a, HasCoproduct (rowObjects W F a); infer_instance)
    (by change ∀ a, HasCoequalizer (rowLeft W F a) (rowRight W F a); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedRelations W F aa); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedObjects W F aa); infer_instance)
    (by change ∀ aa, HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa); infer_instance)
    (fun aa bb => mixed0_condition W F aa bb)
    (fun aa bb => mixed1_condition W F aa bb)
    (by change HasCoproduct (outerRelations W F); infer_instance)
    (by change HasCoproduct (outerObjects W F); infer_instance)
    (by change HasCoequalizer (outerLeft W F) (outerRight W F); infer_instance)
    (by change HasCoproduct (simultaneousRelations W F); infer_instance)
    (by change HasCoproduct (summands W F); infer_instance)
    (by change HasCoequalizer (simultaneousLeft W F) (simultaneousRight W F); infer_instance) a b
  have hh := h.1
  change iteratedGenerator W F a b ≫ (presentationIso W F).hom = generator W F (a, b) at hh
  exact hh

/-- The inverse presentation comparison preserves the same two-coordinate generators. -/
@[reassoc]
theorem presentationIso_inv_generator (a : A) (b : B) :
    generator W F (a, b) ≫ (presentationIso W F).inv = iteratedGenerator W F a b := by
  have h := @IteratedCoequalizer.fubiniIso_generators V inferInstance A B
    (summands W F) (bRelations W F) (bFace0 W F) (bFace1 W F)
    (aRelations W F)
    (fun p : (A × A) × (B × B) => mixedRelations W F p.1 p.2)
    (fun p => mixedFace0 W F p.1 p.2)
    (fun p => mixedFace1 W F p.1 p.2)
    (aFace0 W F) (aFace1 W F)
    (by change ∀ a, HasCoproduct (rowRelations W F a); infer_instance)
    (by change ∀ a, HasCoproduct (rowObjects W F a); infer_instance)
    (by change ∀ a, HasCoequalizer (rowLeft W F a) (rowRight W F a); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedRelations W F aa); infer_instance)
    (by change ∀ aa, HasCoproduct (mixedObjects W F aa); infer_instance)
    (by change ∀ aa, HasCoequalizer (mixedLeft W F aa) (mixedRight W F aa); infer_instance)
    (fun aa bb => mixed0_condition W F aa bb)
    (fun aa bb => mixed1_condition W F aa bb)
    (by change HasCoproduct (outerRelations W F); infer_instance)
    (by change HasCoproduct (outerObjects W F); infer_instance)
    (by change HasCoequalizer (outerLeft W F) (outerRight W F); infer_instance)
    (by change HasCoproduct (simultaneousRelations W F); infer_instance)
    (by change HasCoproduct (summands W F); infer_instance)
    (by change HasCoequalizer (simultaneousLeft W F) (simultaneousRight W F); infer_instance) a b
  have hh := h.2
  change generator W F (a, b) ≫ (presentationIso W F).inv = iteratedGenerator W F a b at hh
  exact hh

end Fubini

variable [HasCoproduct (Fubini.outerObjects W F)]
  [HasCoproduct (Fubini.outerRelations W F)]
  [HasCoequalizer (Fubini.outerLeft W F) (Fubini.outerRight W F)]
  [HasCoproduct (objects W F)] [HasCoproduct (relations W F)]
  [HasCoequalizer (leftMap W F) (rightMap W F)]
  [HasCoproduct (Fubini.simultaneousRelations W F)]
  [HasCoequalizer (Fubini.simultaneousLeft W F) (Fubini.simultaneousRight W F)]

/-- Fubini identifies the iterated weighted presentation with the actual product weighted coend. -/
def fubiniIso : Fubini.iteratedCoend W F ≅ weightedCoend W F :=
  Fubini.presentationIso W F ≪≫ Fubini.productIso W F

/-- The forward weighted Fubini comparison preserves the original product generator. -/
@[reassoc]
theorem fubiniIso_hom_generator (a : A) (b : B) :
    Fubini.iteratedGenerator W F a b ≫ (fubiniIso W F).hom = ι W F (a, b) := by
  change Fubini.iteratedGenerator W F a b ≫
      (Fubini.presentationIso W F).hom ≫ (Fubini.productIso W F).hom = _
  rw [← Category.assoc, Fubini.presentationIso_hom_generator,
    Fubini.productIso_hom_generator]

/-- The inverse weighted Fubini comparison preserves the same original product generator. -/
@[reassoc]
theorem fubiniIso_inv_generator (a : A) (b : B) :
    ι W F (a, b) ≫ (fubiniIso W F).inv = Fubini.iteratedGenerator W F a b := by
  change ι W F (a, b) ≫
      (Fubini.productIso W F).inv ≫ (Fubini.presentationIso W F).inv = _
  rw [← Category.assoc, Fubini.productIso_inv_generator,
    Fubini.presentationIso_inv_generator]

end CategoryTheory.Enriched.weightedCoend
