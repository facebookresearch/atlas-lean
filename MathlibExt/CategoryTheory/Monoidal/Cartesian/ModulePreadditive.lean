/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Module
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Preadditivity of modules over an internal ring

In a Cartesian category with a chosen braiding and an internal ring `R`, internal linear maps
form an additive subgroup of `M.X ⟶ N.X`. The resulting preadditive structure satisfies
`(f + g).hom = f.hom + g.hom`, where the right hand side is
`lift f.hom g.hom ≫ AddMonObj.add`. Composition satisfies
`(f + g) ≫ h = f ≫ h + g ≫ h` and `h ≫ (f + g) = h ≫ f + h ≫ g`.

For every parameter object `A`, the induced linear map on `A ⟶ M.X` preserves pointwise sums
and differences. No commutativity of the scalar multiplication, closedness, or additional limits
are assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R]

/-- In a braided Cartesian category, modules over an internal ring `R` form a preadditive category.
The carrier of `f + g` is `lift f.hom g.hom ≫ AddMonObj.add`, the zero carrier is
`toUnit _ ≫ AddMonObj.zero`, and the negative carrier is `f.hom ≫ AddGrpObj.neg`.
Both left and right composition distribute over addition. -/
instance preadditive : Preadditive (ModuleObjCat R) where
  homGroup M N :=
    let S : AddSubgroup (M.X ⟶ N.X) :=
      { carrier := {f | IsModuleObjHom R f}
        zero_mem' := IsModuleObjHom.ofPointLaws R 0
          (by intros; simp [AddMonObj.comp_zero])
          (by intros; simp [AddMonObj.comp_zero])
        add_mem' := by
          intro f g hf hg
          let : IsModuleObjHom R f := hf
          let : IsModuleObjHom R g := hg
          apply IsModuleObjHom.ofPointLaws R (f + g)
          · intro A x y
            simp only [AddMonObj.comp_add, AddMonObj.add_comp]
            exact add_add_add_comm _ _ _ _
          · intro A r x
            simp only [AddMonObj.comp_add, IsModHom.map_smul, smul_add]
        neg_mem' := by
          intro f hf
          let : IsModuleObjHom R f := hf
          apply IsModuleObjHom.ofPointLaws R (-f)
          · intro A x y
            simp only [AddGrpObj.comp_neg, AddMonObj.add_comp, neg_add]
          · intro A r x
            simp only [AddGrpObj.comp_neg, IsModHom.map_smul, smul_neg] }
    let e : (M ⟶ N) ≃ S :=
      { toFun f := ⟨f.hom, f.isModuleObjHom⟩
        invFun f := { hom := f.val, isModuleObjHom := f.property }
        left_inv _ := Hom.ext rfl
        right_inv _ := Subtype.ext rfl }
    e.addCommGroup
  add_comp M N P f g h := by
    apply hom_ext
    change (f.hom + g.hom) ≫ h.hom = f.hom ≫ h.hom + g.hom ≫ h.hom
    exact AddMonObj.add_comp f.hom g.hom h.hom
  comp_add M N P h f g := by
    apply hom_ext
    change h.hom ≫ (f.hom + g.hom) = h.hom ≫ f.hom + h.hom ≫ g.hom
    exact AddMonObj.comp_add h.hom f.hom g.hom

/-- For internal `R`-modules in a braided Cartesian category, the zero module morphism has the
zero ambient carrier, namely `toUnit M.X ≫ AddMonObj.zero`. -/
@[simp]
lemma hom_zero (M N : ModuleObjCat R) : (0 : M ⟶ N).hom = (0 : M.X ⟶ N.X) := rfl

/-- For internal `R`-linear maps, the carrier of `f + g` is
`f.hom + g.hom = lift f.hom g.hom ≫ AddMonObj.add`. -/
@[simp]
lemma hom_add {M N : ModuleObjCat R} (f g : M ⟶ N) :
    (f + g).hom = f.hom + g.hom := rfl

/-- For an internal `R`-linear map, the carrier of `-f` is
`-f.hom = f.hom ≫ AddGrpObj.neg`. -/
@[simp]
lemma hom_neg {M N : ModuleObjCat R} (f : M ⟶ N) : (-f).hom = -f.hom := rfl

/-- For internal `R`-linear maps, the carrier of `f - g` is `f.hom - g.hom`. -/
@[simp]
lemma hom_sub {M N : ModuleObjCat R} (f g : M ⟶ N) :
    (f - g).hom = f.hom - g.hom := rfl

/-- For `n : ℕ` and an internal `R`-linear map `f`, the carrier of the additive multiple `n • f`
is the same additive multiple `n • f.hom` of its ambient carrier. -/
@[simp]
lemma hom_nsmul {M N : ModuleObjCat R} (n : ℕ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := rfl

/-- For `n : ℤ` and an internal `R`-linear map `f`, the carrier of the additive multiple `n • f`
is the same additive multiple `n • f.hom` of its ambient carrier. -/
@[simp]
lemma hom_zsmul {M N : ModuleObjCat R} (n : ℤ) (f : M ⟶ N) :
    (n • f).hom = n • f.hom := rfl

/-- For internal `R`-modules `M,N` in a braided Cartesian category, the carrier assignment
`f ↦ f.hom` is an additive group homomorphism `(M ⟶ N) →+ (M.X ⟶ N.X)`.
It sends zero to zero and a sum to the pointwise sum of the carrier arrows. -/
@[simps]
def homAddHom (M N : ModuleObjCat R) : (M ⟶ N) →+ (M.X ⟶ N.X) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For every parameter object `A`, the zero morphism of internal `R`-modules induces the zero
linear map `(A ⟶ M.X) →ₗ[(A ⟶ R)] (A ⟶ N.X)`. -/
@[simp]
lemma Hom.linearMap_zero (M N : ModuleObjCat R) (A : C) :
    (0 : M ⟶ N).linearMap A = 0 := by
  ext x
  simp [AddMonObj.comp_zero]

/-- For internal `R`-linear maps `f,g` and every parameter object `A`, the map induced by `f + g`
is `f.linearMap A + g.linearMap A`. -/
@[simp]
lemma Hom.linearMap_add {M N : ModuleObjCat R} (f g : M ⟶ N) (A : C) :
    (f + g).linearMap A = f.linearMap A + g.linearMap A := by
  ext x
  simp [AddMonObj.comp_add]

/-- For internal `R`-linear maps `f,g` and every parameter object `A`, the map induced by `f - g`
is `f.linearMap A - g.linearMap A`. -/
@[simp]
lemma Hom.linearMap_sub {M N : ModuleObjCat R} (f g : M ⟶ N) (A : C) :
    (f - g).linearMap A = f.linearMap A - g.linearMap A := by
  ext x
  simp [AddGrpObj.comp_sub]

end CategoryTheory.ModuleObjCat
