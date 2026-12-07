/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Binary products of internal modules

The chosen Cartesian product of the carriers is an internal module with componentwise
scalar multiplication. Its projections and pairing are the original ambient arrows.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj ModuleObj MonoidalLeftAction

namespace CategoryTheory.ModuleObjCat

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

section

variable (M N : ModuleObjCat R)

local notation "P" => (M.X ⊗ N.X)
local notation "pr₁" => fst M.X N.X
local notation "pr₂" => snd M.X N.X

private def productSMul : R ⊗ P ⟶ P :=
  lift ((R ⊴ₗ pr₁) ≫ γ[R, M.X]) ((R ⊴ₗ pr₂) ≫ γ[R, N.X])

@[reassoc] private theorem productSMul_fst : productSMul M N ≫ pr₁ = (R ⊴ₗ pr₁) ≫ γ[R, M.X] :=
  lift_fst _ _

@[reassoc] private theorem productSMul_snd : productSMul M N ≫ pr₂ = (R ⊴ₗ pr₂) ≫ γ[R, N.X] :=
  lift_snd _ _

@[instance_reducible]
private def productAction : ModObj R P where
  smul := productSMul M N
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp only [Category.assoc, productSMul, lift_fst, lift_snd]
      rw [← Category.assoc, ← MonoidalLeftAction.action_exchange, Category.assoc,
        ModObj.one_smul, ← MonoidalLeftAction.actionUnitIso_hom_naturality]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext
    all_goals
      simp only [Category.assoc, productSMul, lift_fst, lift_snd]
      rw [← Category.assoc, ← MonoidalLeftAction.action_exchange, Category.assoc, ModObj.mul_smul]
    · slice_rhs 2 4 =>
        rw [← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
          lift_fst, MonoidalLeftAction.actionHomRight_comp]
      rw [← Category.assoc, show
        ((R ⊗ R) ⊴ₗ pr₁) ≫ (αₗ R R M.X).hom =
          (αₗ R R P).hom ≫ R ⊴ₗ R ⊴ₗ pr₁ by simp]
      simp only [Category.assoc]
    · slice_rhs 2 4 =>
        rw [← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
          lift_snd, MonoidalLeftAction.actionHomRight_comp]
      rw [← Category.assoc, show
        ((R ⊗ R) ⊴ₗ pr₂) ≫ (αₗ R R N.X).hom =
          (αₗ R R P).hom ≫ R ⊴ₗ R ⊴ₗ pr₂ by simp]
      simp only [Category.assoc]

attribute [local instance] productAction

private theorem scalar_fst {T : C} (r : T ⟶ R) (p : T ⟶ P) :
    (r • p) ≫ pr₁ = r • (p ≫ pr₁) := by
  change (lift r p ≫ productSMul M N) ≫ pr₁ = lift r (p ≫ pr₁) ≫ _
  rw [Category.assoc, productSMul_fst]
  change lift r p ≫ (R ◁ pr₁) ≫ _ = _
  rw [lift_whiskerLeft_assoc]

private theorem scalar_snd {T : C} (r : T ⟶ R) (p : T ⟶ P) :
    (r • p) ≫ pr₂ = r • (p ≫ pr₂) := by
  change (lift r p ≫ productSMul M N) ≫ pr₂ = lift r (p ≫ pr₂) ≫ _
  rw [Category.assoc, productSMul_snd]
  change lift r p ≫ (R ◁ pr₂) ≫ _ = _
  rw [lift_whiskerLeft_assoc]

private theorem add_fst {T : C} (x y : T ⟶ P) :
    (x + y) ≫ pr₁ = (x ≫ pr₁) + (y ≫ pr₁) := AddMonObj.add_comp x y _

private theorem add_snd {T : C} (x y : T ⟶ P) :
    (x + y) ≫ pr₂ = (x ≫ pr₂) + (y ≫ pr₂) := AddMonObj.add_comp x y _

/-- The native module structure on the Cartesian tensor carries the componentwise action. -/
@[instance_reducible]
def binaryProductModule : ModuleObj R P where
  toAddGrpObj := inferInstance
  toIsCommAddMonObj := (isCommAddMonObj_iff_isAddCommutative P).2 fun T ↦
    ⟨⟨fun x y ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · simpa only [AddMonObj.add_comp] using add_comm (x ≫ pr₁) (y ≫ pr₁)
      · simpa only [AddMonObj.add_comp] using add_comm (x ≫ pr₂) (y ≫ pr₂)⟩⟩
  toModObj := productAction M N
  smul_add := (smul_add_iff R P).2 fun _ r x y ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [scalar_fst, AddMonObj.add_comp, smul_add]
    · simp only [scalar_snd, AddMonObj.add_comp, smul_add]
  add_smul := (add_smul_iff R P).2 fun _ r s x ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [scalar_fst, AddMonObj.add_comp, add_smul]
    · simp only [scalar_snd, AddMonObj.add_comp, add_smul]

end

/-- The internal module on the actual Cartesian product of the two carriers. -/
@[expose] def binaryProduct (M N : ModuleObjCat R) : ModuleObjCat R :=
  { X := M.X ⊗ N.X, moduleObj := binaryProductModule M N }

/-- The carrier of the bundled product is the chosen Cartesian tensor. -/
@[simp] theorem binaryProduct_X (M N : ModuleObjCat R) :
    (binaryProduct M N).X = M.X ⊗ N.X := rfl

/-- The first linear projection is the original Cartesian first projection. -/
def binaryProductFst (M N : ModuleObjCat R) : binaryProduct M N ⟶ M := by
  letI : ModuleObj R (M.X ⊗ N.X) := binaryProductModule M N
  exact Hom.ofPointLaws (fst M.X N.X) (add_fst M N) (scalar_fst M N)

/-- The second linear projection is the original Cartesian second projection. -/
def binaryProductSnd (M N : ModuleObjCat R) : binaryProduct M N ⟶ N := by
  letI : ModuleObj R (M.X ⊗ N.X) := binaryProductModule M N
  exact Hom.ofPointLaws (snd M.X N.X) (add_snd M N) (scalar_snd M N)

/-- The carrier map of the first projection is `fst`. -/
@[simp] theorem binaryProductFst_hom (M N : ModuleObjCat R) :
    (binaryProductFst M N).hom = fst M.X N.X := by rfl

/-- The carrier map of the second projection is `snd`. -/
@[simp] theorem binaryProductSnd_hom (M N : ModuleObjCat R) :
    (binaryProductSnd M N).hom = snd M.X N.X := by rfl

/-- The linear pairing uses the original Cartesian lift of the two carrier maps. -/
def binaryProductLift {L M N : ModuleObjCat R} (f : L ⟶ M) (g : L ⟶ N) :
    L ⟶ binaryProduct M N := by
  letI : ModuleObj R (M.X ⊗ N.X) := binaryProductModule M N
  exact Hom.ofPointLaws (lift f.hom g.hom)
    (fun x y ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · change ((x + y) ≫ lift f.hom g.hom) ≫ fst M.X N.X =
          (x ≫ lift f.hom g.hom + y ≫ lift f.hom g.hom) ≫ fst M.X N.X
        simp only [Category.assoc, lift_fst, AddMonObj.add_comp]
      · change ((x + y) ≫ lift f.hom g.hom) ≫ snd M.X N.X =
          (x ≫ lift f.hom g.hom + y ≫ lift f.hom g.hom) ≫ snd M.X N.X
        simp only [Category.assoc, lift_snd, AddMonObj.add_comp])
    (fun r x ↦ by
      apply CartesianMonoidalCategory.hom_ext
      · change ((r • x) ≫ lift f.hom g.hom) ≫ fst M.X N.X =
          (r • (x ≫ lift f.hom g.hom)) ≫ fst M.X N.X
        simp only [Category.assoc, lift_fst, scalar_fst, IsModHom.map_smul]
      · change ((r • x) ≫ lift f.hom g.hom) ≫ snd M.X N.X =
          (r • (x ≫ lift f.hom g.hom)) ≫ snd M.X N.X
        simp only [Category.assoc, lift_snd, scalar_snd, IsModHom.map_smul])

/-- The underlying map of the linear pairing is the ambient pairing. -/
@[simp] theorem binaryProductLift_hom {L M N : ModuleObjCat R} (f : L ⟶ M) (g : L ⟶ N) :
    (binaryProductLift f g).hom = lift f.hom g.hom := by rfl

/-- The actual Cartesian projections exhibit the bundled module as the binary product. -/
def binaryProductIsLimit (M N : ModuleObjCat R) :
    IsLimit (BinaryFan.mk (binaryProductFst M N) (binaryProductSnd M N)) :=
  BinaryFan.isLimitMk
    (fun s ↦ binaryProductLift s.fst s.snd)
    (fun s ↦ hom_ext (lift_fst s.fst.hom s.snd.hom))
    (fun s ↦ hom_ext (lift_snd s.fst.hom s.snd.hom))
    (fun s f hfst hsnd ↦ by
      apply hom_ext
      apply CartesianMonoidalCategory.hom_ext
      · exact (congrArg Hom.hom hfst).trans (lift_fst s.fst.hom s.snd.hom).symm
      · exact (congrArg Hom.hom hsnd).trans (lift_snd s.fst.hom s.snd.hom).symm)

end CategoryTheory.ModuleObjCat
