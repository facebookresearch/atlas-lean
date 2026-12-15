/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapBase
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Native graded Ext actions of actual resolution chain maps

An actual chain map determines its original base map through the native
augmentation. Native Ext precomposition gives its graded action. The
native term formula reads the actual chain-map component, while genuine
native homotopies make the same action. Identity, composition, coefficient
naturality and higher product compatibility use the existing Ext APIs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y Z M N : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
variable (S : ProjectiveResolution Z)

/-- The existing native Ext action of the original base map earned from the actual chain map. -/
def chainExtAction (u : P.complex ⟶ Q.complex) (M : C) (n : ℕ) :
    Ext.{w} Y M n →+ Ext.{w} X M n :=
  Ext.precomp (Ext.mk₀ (chainBaseMap P Q u)) M (zero_add n)

/-- The native graded action reads the actual original degree-n component. -/
theorem chainExtAction_extMk (u : P.complex ⟶ Q.complex) (n : ℕ)
    (f : Q.complex.X n ⟶ M) (hf : Q.complex.d (n + 1) n ≫ f = 0) :
    chainExtAction P Q u M n (Q.extMk f (n + 1) rfl hf) =
      P.extMk (u.f n ≫ f) (n + 1) rfl (by simp [← u.comm_assoc, hf]) := by
  simpa only [chainExtAction, homOfChainMap_hom] using
    CategoryTheory.ProjectiveResolution.mk₀_comp_extMk (R := Q) f (n + 1) rfl hf
      (homOfChainMap P Q u)

@[simp] theorem chainExtAction_id (n : ℕ) (α : Ext.{w} X M n) :
    chainExtAction P P (𝟙 P.complex) M n α = α := by
  change (Ext.mk₀ (chainBaseMap P P (𝟙 P.complex))).comp α (zero_add n) = α
  rw [chainBaseMap_id, Ext.mk₀_id_comp]

/-- The actual graded action composes contravariantly in the two original chain maps. -/
theorem chainExtAction_comp (u : P.complex ⟶ Q.complex) (v : Q.complex ⟶ S.complex)
    (n : ℕ) (α : Ext.{w} Z M n) : chainExtAction P S (u ≫ v) M n α =
      chainExtAction P Q u M n (chainExtAction Q S v M n α) := by
  change (Ext.mk₀ (chainBaseMap P S (u ≫ v))).comp α (zero_add n) =
    (Ext.mk₀ (chainBaseMap P Q u)).comp
      ((Ext.mk₀ (chainBaseMap Q S v)).comp α (zero_add n)) (zero_add n)
  rw [chainBaseMap_comp, ← Ext.mk₀_comp_mk₀]
  exact Ext.comp_assoc _ _ _ rfl (zero_add n) (by omega)

/-- Actual native chain homotopies produce identical original graded Ext actions. -/
theorem chainExtAction_homotopy {u v : P.complex ⟶ Q.complex} (H : Homotopy u v)
    (n : ℕ) (α : Ext.{w} Y M n) : chainExtAction P Q u M n α =
      chainExtAction P Q v M n α := by
  change (Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add n) =
    (Ext.mk₀ (chainBaseMap P Q v)).comp α (zero_add n)
  rw [chainBaseMap_eq_of_homotopy P Q H]

/-- Coefficient morphisms retain the original graded action of an actual chain map. -/
theorem chainExtAction_coefficient (u : P.complex ⟶ Q.complex) (n : ℕ)
    (α : Ext.{w} Y M n) (f : M ⟶ N) :
    chainExtAction P Q u N n (α.comp (Ext.mk₀ f) (add_zero n)) =
      (chainExtAction P Q u M n α).comp (Ext.mk₀ f) (add_zero n) := by
  change (Ext.mk₀ (chainBaseMap P Q u)).comp (α.comp (Ext.mk₀ f) (add_zero n)) (zero_add n) =
    ((Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add n)).comp (Ext.mk₀ f) (add_zero n)
  exact (Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega)).symm

/-- The actual chain-map action on a higher product acts on the first factor of that product. -/
theorem chainExtAction_product (u : P.complex ⟶ Q.complex) (p q t : ℕ) (h : p + q = t)
    (α : Ext.{w} Y Z p) (β : Ext.{w} Z M q) :
    chainExtAction P Q u M t (α.comp β h) =
      (chainExtAction P Q u Z p α).comp β h := by
  change (Ext.mk₀ (chainBaseMap P Q u)).comp (α.comp β h) (zero_add t) =
    ((Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add p)).comp β h
  exact (Ext.comp_assoc _ _ _ (zero_add p) h (by omega)).symm

/-- An already augmented native resolution morphism gives the same native source action. -/
theorem chainExtAction_of_hom {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f)
    (n : ℕ) (α : Ext.{w} Y M n) : chainExtAction P Q φ.hom M n α =
      (Ext.mk₀ f).comp α (zero_add n) := by
  change (Ext.mk₀ (chainBaseMap P Q φ.hom)).comp α (zero_add n) = _
  rw [chainBaseMap_of_hom]

end CategoryTheory.ProjectiveResolution
