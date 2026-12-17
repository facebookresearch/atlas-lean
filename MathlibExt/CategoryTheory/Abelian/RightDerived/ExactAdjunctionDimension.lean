/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactTargetCoefficientProperties
public import MathlibExt.CategoryTheory.Abelian.RightDerived.FaithfulExactTargetDimension
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition

/-!
# Dimension and coefficient maps from exact faithful adjunctions

For an adjunction `L : E ⥤ D ⊣ R : D ⥤ E`, faithfulness of `R` makes the counit
pointwise epic and makes `R ⋙ L` faithful. Dually, faithfulness of `L` makes the
unit pointwise monic and makes `L ⋙ R` faithful. When both adjoints are exact and
additive, these original coefficient maps remain epic or monic after ordinary
right derivation. Cohomological support and dimension can be tested after the
counit composite even when the left adjoint is not assumed faithful.

The coefficient maps are the native whiskerings of the original unit and counit.
Their original degree-zero units satisfy `NatTrans.rightDerived_toRightDerivedZero`.
Exactness requires finite-limit preservation by `L` and finite-colimit preservation
by `R`; the other two preservation properties follow from the adjunction.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC vC uD vD uE vE

namespace CategoryTheory.Adjunction

variable {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
  {L : E ⥤ D} {R : D ⥤ E} (adj : L ⊣ R)

include adj

/-- Faithfulness of the left adjoint makes its composite with the right
adjoint faithful, by the monic original unit. -/
theorem faithful_left_comp_right [L.Faithful] : (L ⋙ R).Faithful where
  map_injective {X Y f g} hfg := by
    apply (cancel_mono (adj.unit.app Y)).mp
    calc
      f ≫ adj.unit.app Y = adj.unit.app X ≫ (L ⋙ R).map f := adj.unit.naturality f
      _ = adj.unit.app X ≫ (L ⋙ R).map g := congrArg (fun h => adj.unit.app X ≫ h) hfg
      _ = g ≫ adj.unit.app Y := (adj.unit.naturality g).symm

/-- Faithfulness of the right adjoint makes its composite with the left
adjoint faithful, by the epic original counit. -/
theorem faithful_right_comp_left [R.Faithful] : (R ⋙ L).Faithful where
  map_injective {X Y f g} hfg := by
    apply (cancel_epi (adj.counit.app X)).mp
    calc
      adj.counit.app X ≫ f = (R ⋙ L).map f ≫ adj.counit.app Y :=
        (adj.counit.naturality f).symm
      _ = (R ⋙ L).map g ≫ adj.counit.app Y := congrArg (fun h => h ≫ adj.counit.app Y) hfg
      _ = adj.counit.app X ≫ g := adj.counit.naturality g

variable [Abelian D] [Abelian E] [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits R]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]

/-- For exact additive adjoints with faithful left adjoint, the original
adjunction unit induces a monic ordinary derived coefficient map in every degree. -/
theorem rightDerived_unit_mono [L.Faithful] (F : C ⥤ E) [F.Additive] (n : ℕ) (X : C) :
    Mono ((NatTrans.rightDerived (Functor.whiskerLeft F adj.unit) n).app X) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  exact (Functor.rightDerived_postcomposition_mono_iff F (𝟭 E) (L ⋙ R) adj.unit n X).mpr
    (by infer_instance)

/-- For exact additive adjoints with faithful right adjoint, the original
adjunction counit induces an epic ordinary derived coefficient map in every degree. -/
theorem rightDerived_counit_epi [R.Faithful] (F : C ⥤ D) [F.Additive] (n : ℕ) (X : C) :
    Epi ((NatTrans.rightDerived (Functor.whiskerLeft F adj.counit) n).app X) := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  exact (Functor.rightDerived_postcomposition_epi_iff F (R ⋙ L) (𝟭 D) adj.counit n X).mpr
    (by infer_instance)

/-- Exact additive adjoints with faithful right adjoint preserve the full
ordinary derived support after postcomposition by `R ⋙ L`. -/
theorem rightDerived_support_counit_composite [R.Faithful] (F : C ⥤ D) [F.Additive] :
    FunctorFamily.support (F ⋙ (R ⋙ L)).rightDerived = FunctorFamily.support F.rightDerived := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : (R ⋙ L).Faithful := adj.faithful_right_comp_left
  exact Functor.rightDerived_support_postcomposition F (R ⋙ L)

/-- A uniform cohomological upper bound is preserved and reflected after
postcomposition by `R ⋙ L` for exact additive adjoints with faithful right adjoint. -/
theorem rightDerived_vanishesAbove_counit_composite_iff [R.Faithful]
    (F : C ⥤ D) [F.Additive] (d : ℕ) :
    FunctorFamily.VanishesAbove (F ⋙ (R ⋙ L)).rightDerived d ↔
      FunctorFamily.VanishesAbove F.rightDerived d := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : (R ⋙ L).Faithful := adj.faithful_right_comp_left
  exact Functor.rightDerived_vanishesAbove_postcomposition_iff F (R ⋙ L) d

/-- Exact additive adjoints with faithful right adjoint preserve the top
nonzero ordinary derived degree and all higher vanishing after `R ⋙ L`. -/
theorem rightDerived_hasDimension_counit_composite_iff [R.Faithful]
    (F : C ⥤ D) [F.Additive] (d : ℕ) :
    FunctorFamily.HasDimension (F ⋙ (R ⋙ L)).rightDerived d ↔
      FunctorFamily.HasDimension F.rightDerived d := by
  letI : L.IsLeftAdjoint := adj.isLeftAdjoint
  letI : R.IsRightAdjoint := adj.isRightAdjoint
  letI : (R ⋙ L).Faithful := adj.faithful_right_comp_left
  exact Functor.rightDerived_hasDimension_postcomposition_iff F (R ⋙ L) d

end CategoryTheory.Adjunction
