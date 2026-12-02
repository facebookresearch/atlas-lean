/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/-
Completed Apache source port from TauCeti, commit 62bbc0596dc3539d488232e4e924a338548ea0a9.
Original copyright and authors are retained; module/namespace paths are adapted for Atlas.
Source: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/TauCeti/CategoryTheory/Monoidal/Mod/InternalHom.lean
License: https://github.com/TauCetiProject/TauCeti/blob/62bbc0596dc3539d488232e4e924a338548ea0a9/LICENSE
-/

public import MathlibExt.CategoryTheory.Monoidal.Mod.TensorHom
public import MathlibExt.AlgebraicTopology.SpectraSource.CategoryTheory.Monoidal.Mod.Bimodule

/-!
# Internal Homs with the source scalar action

Over a commutative monoid in a braided closed category, the ambient object of linear maps
is a module whose action is precomposition by the source action. The scalar crosses the
source by the inverse braiding from the scalar to the source before evaluation.

This source-action construction uses the canonical ambient linear-map equalizer and its
unbraided tensor–Hom adjunction. The crossing direction is part of its data; it is retained
without assuming symmetry of the braiding.
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj MonoidalClosed Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

section commutative

variable [BraidedCategory C] [IsCommMonObj A] [MonoidalClosed C] [HasEqualizers C]

/-- Evaluation after acting on the argument, `m ⊗ (a ⊗ f) ↦ f (a • m)`, as an `A`-linear map
`M ⊗ (A ⊗ Hom_A(M, N)) ⟶ N`. -/
private noncomputable def ihomSmulAux (M N : Mod C A) :
    (tensorLeft M).obj (A ⊗ (ihom M).obj N) ⟶ N :=
  Hom.mk' ((α_ M.X A _).inv ≫ (toBimod.obj M).actRight ▷ _ ≫ uncurry (ihomι M N)) (by
    simp only [tensorLeft_smul, selfLeftAction_actionHomRight, whiskerLeft_comp, Category.assoc]
    rw [← smul_comp_uncurry_ihomι, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ← (Iso.inv_comp_eq _).2 (toBimod.obj M).middle_assoc,
      associator_inv_naturality_left_assoc]
    simp only [comp_whiskerRight, Category.assoc]
    have h : (α_ A M.X (A ⊗ (ihom M).obj N)).inv ≫ (α_ (A ⊗ M.X) A ((ihom M).obj N)).inv =
        A ◁ (α_ M.X A ((ihom M).obj N)).inv ≫ (α_ A (M.X ⊗ A) ((ihom M).obj N)).inv ≫
          (α_ A M.X A).inv ▷ (ihom M).obj N := by
      monoidal
    simp only [selfLeftAction_actionObj]
    rw [reassoc_of% h])

/-- The action on `Hom_A(M, N)` is precomposition with the action on `M`. -/
@[reassoc]
private lemma whiskerLeft_ihomSmul_comp_uncurry_ihomι (M N : Mod C A) :
    M.X ◁ ihomHomEquiv M _ N (ihomSmulAux M N) ≫ uncurry (ihomι M N) =
      (α_ M.X A _).inv ≫ (toBimod.obj M).actRight ▷ _ ≫ uncurry (ihomι M N) := by
  rw [← uncurry_natural_left, ihomHomEquiv_apply_comp_ihomι, uncurry_curry]
  rfl

/-- Over a commutative monoid `A`, the object `Hom_A(M, N)` of `A`-linear maps is a left
`A`-module, with `(a • f) m = f (a • m)`. -/
@[instance_reducible]
noncomputable def ihomModObj (M N : Mod C A) : ModObj A ((ihom M).obj N) where
  smul := ihomHomEquiv M _ N (ihomSmulAux M N)
  one_smul := by
    apply ihom_hom_ext_uncurry
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionUnitIso, whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_ihomSmul_comp_uncurry_ihomι, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, (toBimod.obj M).actRight_one]
    simp
  mul_smul := by
    apply ihom_hom_ext_uncurry
    simp only [selfLeftAction_actionObj, selfLeftAction_actionHomLeft,
      selfLeftAction_actionHomRight, selfLeftAction_actionAssocIso, whiskerLeft_comp,
      Category.assoc]
    -- Expand both actions as precomposition with the right action on `M`, then compare the two
    -- right actions on `M ⊗ A ⊗ A` by associativity of the right action.
    rw [whiskerLeft_ihomSmul_comp_uncurry_ihomι, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      whiskerLeft_ihomSmul_comp_uncurry_ihomι, associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc, (Iso.inv_comp_eq _).1 (toBimod.obj M).right_assoc.symm]
    simp only [comp_whiskerRight, Category.assoc]
    have h : M.X ◁ (α_ A A ((ihom M).obj N)).hom ≫ (α_ M.X A (A ⊗ (ihom M).obj N)).inv ≫
        (α_ (M.X ⊗ A) A ((ihom M).obj N)).inv ≫ (α_ M.X A A).hom ▷ (ihom M).obj N =
          (α_ M.X (A ⊗ A) ((ihom M).obj N)).inv := by
      monoidal
    rw [reassoc_of% h]

/-- The internal hom of left modules over a commutative monoid `A`: `Hom_A(M, N)`, the object of
`A`-linear maps, with `A` acting through its action on `M`. -/
-- An abbreviation so that the underlying objects are `Hom_A(M, N)` without transports.
noncomputable abbrev internalHomFromSource (M : Mod C A) : Mod C A ⥤ Mod C A where
  obj N := letI := ihomModObj M N; ⟨(ihom M).obj N⟩
  map {N N'} g := by
    letI := ihomModObj M N
    letI := ihomModObj M N'
    exact Hom.mk' ((ihom M).map g) (by
      apply ihom_hom_ext_uncurry
      simp only [selfLeftAction_actionObj, selfLeftAction_actionHomRight, whiskerLeft_comp,
        Category.assoc, whiskerLeft_ihom_map_comp_uncurry_ihomι]
      dsimp only [ModObj.smul, ihomModObj]
      simp only [selfLeftAction_actionObj]
      rw [whiskerLeft_ihomSmul_comp_uncurry_ihomι_assoc, whiskerLeft_ihomSmul_comp_uncurry_ihomι,
        associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        whiskerLeft_ihom_map_comp_uncurry_ihomι])
  map_id N := by ext; simp
  map_comp f g := by ext; simp

/-- The action of `A` on `Hom_A(M, N)` is precomposition with the action on `M`:
`(a • f) m = f (a • m)`. -/
@[reassoc]
lemma whiskerLeft_internalHomFromSource_smul_comp_uncurry_ihomι (M N : Mod C A) :
    M.X ◁ ((internalHomFromSource M).obj N).mod.smul ≫ uncurry (ihomι M N) =
      (α_ M.X A _).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ _ ≫ uncurry (ihomι M N) :=
  whiskerLeft_ihomSmul_comp_uncurry_ihomι M N

/-- Compatibility name for the internal Hom with the source scalar action. -/
@[deprecated internalHomFromSource (since := "2026-12-02")]
noncomputable abbrev internalHom (M : Mod C A) : Mod C A ⥤ Mod C A :=
  internalHomFromSource M

/-- Compatibility evaluation law for the source scalar action. -/
@[deprecated whiskerLeft_internalHomFromSource_smul_comp_uncurry_ihomι
  (since := "2026-12-02")]
@[reassoc]
lemma whiskerLeft_internalHom_smul_comp_uncurry_ihomι (M N : Mod C A) :
    M.X ◁ ((internalHom M).obj N).mod.smul ≫ uncurry (ihomι M N) =
      (α_ M.X A _).inv ≫ ((β_ A M.X).inv ≫ γ[A, M.X]) ▷ _ ≫ uncurry (ihomι M N) :=
  whiskerLeft_internalHomFromSource_smul_comp_uncurry_ihomι M N

end commutative

end CategoryTheory.Mod
