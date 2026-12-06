/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.CGWH.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# The inclusion of CGWH spaces into topological spaces preserves binary coproducts

`CGWH.coproductComparisonIso` identifies the topological coproduct of a family `X : I → CGWH`,
`I : Type v`, with the image of its CGWH coproduct, compatibly with every coproduct injection
(`CGWH.coproductComparisonIso_ι`). Hence its forward map is Mathlib's `sigmaComparison`, which is
therefore an isomorphism, and `CGWH.cgwhToTop` preserves the coproduct of every such family. Using
the shape `ULift.{v} WalkingPair`, equivalent to `WalkingPair`, `CGWH.cgwhToTop` preserves binary
coproducts. For the chosen binary coproduct `X ⨿ Y`, the comparison
`cgwhToTop.obj X ⨿ cgwhToTop.obj Y ≅ cgwhToTop.obj (X ⨿ Y)` sends the two topological injections to
`cgwhToTop.map coprod.inl` and `cgwhToTop.map coprod.inr`.
-/

@[expose] public section

universe u v

open CategoryTheory Limits

namespace CGWH

/-- The forward map of `coproductComparisonIso` is Mathlib's `sigmaComparison`. -/
lemma coproductComparisonIso_hom_eq_sigmaComparison {I : Type v} (X : I → CGWH.{u, v}) :
    (coproductComparisonIso X).hom = sigmaComparison cgwhToTop X :=
  Sigma.hom_ext _ _ fun i ↦ (coproductComparisonIso_ι X i).trans (ι_comp_sigmaComparison _ _ _).symm

instance isIso_sigmaComparison {I : Type v} (X : I → CGWH.{u, v}) :
    IsIso (sigmaComparison cgwhToTop X) := by
  rw [← coproductComparisonIso_hom_eq_sigmaComparison]
  infer_instance

/-- `cgwhToTop` preserves the coproduct of every family indexed by a type in universe `v`. -/
instance preservesColimit_discrete {I : Type v} (X : I → CGWH.{u, v}) :
    PreservesColimit (Discrete.functor X) cgwhToTop.{u, v} :=
  PreservesCoproduct.of_iso_comparison cgwhToTop X

instance preservesColimitsOfShape_discrete (I : Type v) :
    PreservesColimitsOfShape (Discrete I) cgwhToTop.{u, v} :=
  preservesColimitsOfShape_of_discrete _

/-- `cgwhToTop` preserves binary coproducts. -/
instance preservesColimitsOfShape_walkingPair :
    PreservesColimitsOfShape (Discrete WalkingPair) cgwhToTop.{u, v} :=
  preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (Equiv.ulift : ULift.{v} WalkingPair ≃ WalkingPair)) cgwhToTop

variable (X Y : CGWH.{u, v})

/-- The comparison of the topological and CGWH binary coproducts. -/
noncomputable abbrev binaryCoproductComparison :
    cgwhToTop.obj X ⨿ cgwhToTop.obj Y ≅ cgwhToTop.obj (X ⨿ Y) :=
  PreservesColimitPair.iso cgwhToTop X Y

/-- The comparison sends the first topological injection to `cgwhToTop.map coprod.inl`. -/
lemma inl_binaryCoproductComparison_hom :
    coprod.inl ≫ (binaryCoproductComparison X Y).hom = cgwhToTop.map (coprod.inl : X ⟶ X ⨿ Y) := by
  rw [PreservesColimitPair.iso_hom, inl_coprodComparison]

/-- The comparison sends the second topological injection to `cgwhToTop.map coprod.inr`. -/
lemma inr_binaryCoproductComparison_hom :
    coprod.inr ≫ (binaryCoproductComparison X Y).hom = cgwhToTop.map (coprod.inr : Y ⟶ X ⨿ Y) := by
  rw [PreservesColimitPair.iso_hom, inr_coprodComparison]

/-- The image under `cgwhToTop` of the chosen CGWH binary cofan, with its literal injections
`cgwhToTop.map coprod.inl` and `cgwhToTop.map coprod.inr`, is a colimit cofan. -/
noncomputable def isColimitBinaryCofanMapInlInr :
    IsColimit (BinaryCofan.mk (cgwhToTop.map (coprod.inl : X ⟶ X ⨿ Y))
      (cgwhToTop.map (coprod.inr : Y ⟶ X ⨿ Y))) :=
  (isColimitMapCoconeBinaryCofanEquiv cgwhToTop coprod.inl coprod.inr)
    (isColimitOfPreserves cgwhToTop (coprodIsCoprod X Y))

end CGWH
