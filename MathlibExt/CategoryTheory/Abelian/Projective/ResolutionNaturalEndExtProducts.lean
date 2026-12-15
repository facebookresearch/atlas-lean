/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.OriginalResolutionNaturalEnd
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Native graded Ext products of original natural coefficient maps

Native exact-functor naturality for the identity functor identifies the
original source and target actions of every natural coefficient. The
actual original resolution map has this native action. The action is
balanced across higher Yoneda products, and native cochain ring powers
retain the same evaluated source and target coefficient powers.
The statements reuse native Ext precomposition and native endomorphism powers.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Native identity-functor naturality identifies the original source and target Ext actions. -/
theorem naturalEnd_ext_comm (τ : 𝟭 C ⟶ 𝟭 C) (n : ℕ) (α : Ext.{w} X Y n) :
    (Ext.mk₀ (τ.app X)).comp α (zero_add n) =
      α.comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  simpa only [Ext.id_mapExactFunctor] using
    (Ext.mapExactFunctor_comp_mk₀_natTransApp α τ).symm

/-- The actual original natural-coefficient cochain map gives the native source action. -/
theorem originalEndHom_chainExtAction (τ : 𝟭 C ⟶ 𝟭 C) (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction P P (originalEndHom P τ).hom Y n α =
      (Ext.mk₀ (τ.app X)).comp α (zero_add n) :=
  chainExtAction_of_hom P P (originalEndHom P τ) n α

/-- The same actual original cochain map gives the native target coefficient action. -/
theorem originalEndHom_chainExtAction_coefficient (τ : 𝟭 C ⟶ 𝟭 C)
    (n : ℕ) (α : Ext.{w} X Y n) :
    chainExtAction P P (originalEndHom P τ).hom Y n α =
      α.comp (Ext.mk₀ (τ.app Y)) (add_zero n) := by
  rw [originalEndHom_chainExtAction]
  exact naturalEnd_ext_comm τ n α

/-- The actual natural coefficient acts compatibly on either factor of a higher native product. -/
theorem originalEndHom_chainExtAction_product (τ : 𝟭 C ⟶ 𝟭 C)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    chainExtAction P P (originalEndHom P τ).hom Z t (α.comp β h) =
      α.comp (chainExtAction Q Q (originalEndHom Q τ).hom Z q β) h := by
  rw [chainExtAction_product, originalEndHom_chainExtAction_coefficient,
    originalEndHom_chainExtAction]
  exact Ext.comp_assoc_of_second_deg_zero _ _ _ h

/-- Native natural coefficients balance the actual higher Yoneda product. -/
theorem naturalEnd_ext_product (τ : 𝟭 C ⟶ 𝟭 C)
    (p q t : ℕ) (h : p + q = t) (α : Ext.{w} X Y p) (β : Ext.{w} Y Z q) :
    (Ext.mk₀ (τ.app X)).comp (α.comp β h) (zero_add t) =
      α.comp ((Ext.mk₀ (τ.app Y)).comp β (zero_add q)) h := by
  calc
    (Ext.mk₀ (τ.app X)).comp (α.comp β h) (zero_add t) =
        ((Ext.mk₀ (τ.app X)).comp α (zero_add p)).comp β h :=
      (Ext.comp_assoc _ _ _ (zero_add p) h (by omega)).symm
    _ = (α.comp (Ext.mk₀ (τ.app Y)) (add_zero p)).comp β h := by
      rw [naturalEnd_ext_comm]
    _ = α.comp ((Ext.mk₀ (τ.app Y)).comp β (zero_add q)) h :=
      Ext.comp_assoc_of_second_deg_zero _ _ _ h

/-- Actual cochain powers give the evaluated original native coefficient powers on the source. -/
theorem originalEndMap_pow_chainExtAction (τ : End (𝟭 C)) (k n : ℕ)
    (α : Ext.{w} X Y n) :
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
      (Ext.mk₀ (((((evaluation C C).obj X).mapEnd (X := 𝟭 C) τ) ^ k).asHom)).comp
        α (zero_add n) := by
  calc
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
        chainExtAction P P (originalEndHom P (τ ^ k).asHom).hom Y n α := by
      rw [← originalEndMap_pow, originalEndMap_asHom]
    _ = (Ext.mk₀ ((τ ^ k).asHom.app X)).comp α (zero_add n) :=
      originalEndHom_chainExtAction P (τ ^ k).asHom n α
    _ = (Ext.mk₀ (((((evaluation C C).obj X).mapEnd (X := 𝟭 C) τ) ^ k).asHom)).comp
        α (zero_add n) :=
      congrArg (fun e : End X => (Ext.mk₀ e.asHom).comp α (zero_add n))
        ((((evaluation C C).obj X).mapEnd (X := 𝟭 C)).map_pow τ k)

/-- The same actual cochain powers give the evaluated native coefficient powers on the target. -/
theorem originalEndMap_pow_chainExtAction_coefficient (τ : End (𝟭 C)) (k n : ℕ)
    (α : Ext.{w} X Y n) :
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
      α.comp (Ext.mk₀ (((((evaluation C C).obj Y).mapEnd (X := 𝟭 C) τ) ^ k).asHom))
        (add_zero n) := by
  calc
    chainExtAction P P (((originalEndMap P τ) ^ k).asHom) Y n α =
        chainExtAction P P (originalEndHom P (τ ^ k).asHom).hom Y n α := by
      rw [← originalEndMap_pow, originalEndMap_asHom]
    _ = α.comp (Ext.mk₀ ((τ ^ k).asHom.app Y)) (add_zero n) :=
      originalEndHom_chainExtAction_coefficient P (τ ^ k).asHom n α
    _ = α.comp (Ext.mk₀ (((((evaluation C C).obj Y).mapEnd (X := 𝟭 C) τ) ^ k).asHom))
        (add_zero n) :=
      congrArg (fun e : End Y => α.comp (Ext.mk₀ e.asHom) (add_zero n))
        ((((evaluation C C).obj Y).mapEnd (X := 𝟭 C)).map_pow τ k)

end CategoryTheory.ProjectiveResolution
