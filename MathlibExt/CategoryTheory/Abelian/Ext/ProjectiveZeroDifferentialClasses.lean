/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: Tsutomu Okano; assistance: Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveProductCoordinates

/-!
# Ext classes when the two Hom differentials vanish

If the outgoing differential of a projective resolution acts as zero on
maps to a coefficient object, every such map is a cocycle. If the incoming
differential also acts as zero, the cocycle map is a linear equivalence
with the positive Ext group. Surjectivity and the kernel calculation come
from the projective-resolution computation of Ext.

Coefficient morphisms act by postcomposition on this reader. They need
no exactness hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X Y Z : C}

/-- Every Hom cocycle defines its Ext class using the chosen projective resolution. -/
def zeroDifferentialExtClassMap (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    (P.complex.X (n + 1) ⟶ Y) →+ Ext.{w} X Y (n + 1) where
  toFun f := P.extMk f (n + 2) (by omega) (hout f)
  map_zero' := P.extMk_zero _ (by omega)
  map_add' f g := (P.add_extMk f g (n + 2) (by omega) (hout f) (hout g)).symm

/-- The projective class map is surjective before using the incoming differential. -/
theorem zeroDifferentialExtClassMap_surjective (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0) :
    Function.Surjective (zeroDifferentialExtClassMap P n hout) := by
  intro a
  obtain ⟨f, hf, hclass⟩ := P.extMk_surjective a (n + 2) (by omega)
  exact ⟨f, hclass⟩

/-- With a zero incoming Hom differential, two cocycles represent the same class exactly when equal. -/
theorem zeroDifferentialExtClassMap_injective (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hin : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0) :
    Function.Injective (zeroDifferentialExtClassMap P n hout) := by
  intro f g hfg
  have hzero : zeroDifferentialExtClassMap P n hout (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  change P.extMk (f - g) (n + 2) (by omega) (hout (f - g)) = 0 at hzero
  obtain ⟨b, hb⟩ := (P.extMk_eq_zero_iff (f - g) (n + 2) (by omega)
    (hout (f - g)) n rfl).mp hzero
  apply sub_eq_zero.mp
  rw [← hb, hin b]

/-- Vanishing of the two Hom differentials gives the positive-degree Ext reader. -/
def zeroDifferentialExtEquiv (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hin : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0) :
    (P.complex.X (n + 1) ⟶ Y) ≃+ Ext.{w} X Y (n + 1) where
  toEquiv := Equiv.ofBijective (zeroDifferentialExtClassMap P n hout)
    ⟨zeroDifferentialExtClassMap_injective P n hout hin,
      zeroDifferentialExtClassMap_surjective P n hout⟩
  map_add' f g := map_add (zeroDifferentialExtClassMap P n hout) f g

@[simp]
theorem zeroDifferentialExtEquiv_apply (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hin : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0)
    (f : P.complex.X (n + 1) ⟶ Y) :
    zeroDifferentialExtEquiv P n hout hin f = P.extMk f (n + 2) (by omega) (hout f) := rfl

/-- The cocycle-to-Ext equivalence is linear over the coefficient ring of the category. -/
def zeroDifferentialExtLinearEquiv {R : Type*} [Ring R] [Linear R C]
    (P : ProjectiveResolution X) (n : ℕ)
    (hout : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hin : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0) :
    (P.complex.X (n + 1) ⟶ Y) ≃ₗ[R] Ext.{w} X Y (n + 1) where
  toAddEquiv := zeroDifferentialExtEquiv P n hout hin
  map_smul' r f := (P.smul_extMk r f (n + 2) (by omega) (hout f)).symm

/-- Coefficient maps postcompose the representing Hom cocycle. -/
theorem zeroDifferentialExtEquiv_coefficient (P : ProjectiveResolution X) (n : ℕ)
    (houtY : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hinY : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0)
    (houtZ : ∀ f : P.complex.X (n + 1) ⟶ Z, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hinZ : ∀ f : P.complex.X n ⟶ Z, P.complex.d (n + 1) n ≫ f = 0)
    (f : P.complex.X (n + 1) ⟶ Y) (g : Y ⟶ Z) :
    (zeroDifferentialExtEquiv P n houtY hinY f).comp (Ext.mk₀ g) (add_zero _) =
      zeroDifferentialExtEquiv P n houtZ hinZ (f ≫ g) :=
  P.extMk_comp_mk₀ f (n + 2) (by omega) (houtY f) g

/-- The inverse Ext reader uses the same coefficient postcomposition. -/
theorem zeroDifferentialExtEquiv_symm_coefficient (P : ProjectiveResolution X) (n : ℕ)
    (houtY : ∀ f : P.complex.X (n + 1) ⟶ Y, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hinY : ∀ f : P.complex.X n ⟶ Y, P.complex.d (n + 1) n ≫ f = 0)
    (houtZ : ∀ f : P.complex.X (n + 1) ⟶ Z, P.complex.d (n + 2) (n + 1) ≫ f = 0)
    (hinZ : ∀ f : P.complex.X n ⟶ Z, P.complex.d (n + 1) n ≫ f = 0)
    (a : Ext.{w} X Y (n + 1)) (g : Y ⟶ Z) :
    (zeroDifferentialExtEquiv P n houtZ hinZ).symm (a.comp (Ext.mk₀ g) (add_zero _)) =
      (zeroDifferentialExtEquiv P n houtY hinY).symm a ≫ g := by
  apply (zeroDifferentialExtEquiv P n houtZ hinZ).injective
  simp only [AddEquiv.apply_symm_apply]
  rw [← zeroDifferentialExtEquiv_coefficient P n houtY hinY houtZ hinZ,
    AddEquiv.apply_symm_apply]

end CategoryTheory.ProjectiveResolution
