/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction

/-!
# Original maps of native self resolutions

A morphism between projective objects acts on their native self
resolutions by the existing singleton functor. Its actual chain map has
the original base morphism and the original native graded Ext action.
Native homotopy comparison identifies it with every augmented lift.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : C} [Projective X] [Projective Y] [Projective Z]

/-- The existing singleton map is an augmented morphism of the native self resolutions. -/
def selfHom (f : X ⟶ Y) : ProjectiveResolution.Hom (self X) (self Y) f where
  hom := (ChainComplex.single₀ C).map f
  hom_f_zero_comp_π_f_zero := by
    change ((ChainComplex.single₀ C).map f).f 0 ≫
        (𝟙 ((ChainComplex.single₀ C).obj Y)).f 0 =
      (𝟙 ((ChainComplex.single₀ C).obj X)).f 0 ≫ ((ChainComplex.single₀ C).map f).f 0
    simp only [HomologicalComplex.id_f, Category.comp_id, Category.id_comp]

@[simp] theorem selfHom_hom (f : X ⟶ Y) :
    (selfHom f).hom = (ChainComplex.single₀ C).map f := rfl

@[simp] theorem selfHom_f_zero (f : X ⟶ Y) : (selfHom f).hom.f 0 = f :=
  ChainComplex.single₀_map_f_zero f

/-- Native self-resolution maps compose in the original order. -/
theorem selfHom_comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) :
    (selfHom (f ≫ g)).hom = (selfHom f).hom ≫ (selfHom g).hom :=
  (ChainComplex.single₀ C).map_comp f g

@[simp] theorem selfHom_id_hom : (selfHom (𝟙 X)).hom = 𝟙 (self X).complex :=
  (ChainComplex.single₀ C).map_id X

/-- The original augmentation recovers the original morphism from its singleton chain map. -/
theorem chainBaseMap_selfHom (f : X ⟶ Y) :
    chainBaseMap (self X) (self Y) (selfHom f).hom = f :=
  chainBaseMap_of_hom _ _ (selfHom f)

/-- The native lift and the original singleton map are related by an actual native homotopy. -/
def selfHom_liftHomotopy (f : X ⟶ Y) :
    Homotopy (lift f (self X) (self Y)) (selfHom f).hom :=
  liftHomotopy f _ _ (liftHom f (self X) (self Y)).hom_comp_π (selfHom f).hom_comp_π

/-- The original singleton map is exactly the native lift in the homotopy category. -/
theorem selfHom_quotient (f : X ⟶ Y) :
    (HomotopyCategory.quotient C _).map (lift f (self X) (self Y)) =
      (HomotopyCategory.quotient C _).map (selfHom f).hom :=
  HomotopyCategory.eq_of_homotopy _ _ (selfHom_liftHomotopy f)

variable [HasExt.{w} C]

/-- The actual self-resolution chain map gives the original native graded Ext precomposition. -/
theorem chainExtAction_selfHom (f : X ⟶ Y) (M : C) (n : ℕ) (α : Ext.{w} Y M n) :
    chainExtAction (self X) (self Y) (selfHom f).hom M n α =
      (Ext.mk₀ f).comp α (zero_add n) :=
  chainExtAction_of_hom _ _ (selfHom f) n α

/-- Degree zero retains the actual composition of the two original morphisms. -/
theorem chainExtAction_selfHom_mk₀ (f : X ⟶ Y) {M : C} (g : Y ⟶ M) :
    chainExtAction (self X) (self Y) (selfHom f).hom M 0 (Ext.mk₀ g) =
      Ext.mk₀ (f ≫ g) := by
  rw [chainExtAction_selfHom, Ext.mk₀_comp_mk₀]

end CategoryTheory.ProjectiveResolution
