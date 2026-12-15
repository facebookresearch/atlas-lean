/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionHomEquiv
public import MathlibExt.CategoryTheory.Abelian.Projective.ResolutionChainMapExtAction

/-!
# Faithful native Ext actions of original resolution homotopy classes

The existing chain-map action depends only on the native homotopy class.
The original-object correspondence identifies it with native Ext
precomposition. Its degree-zero value on the original identity detects
the entire homotopy class. Changing either projective model by native
identity lifts retains this same action in every degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {X Y M : C} (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)

/-- Equality of actual native homotopy classes gives equality of the original graded Ext actions. -/
theorem chainExtAction_eq_of_quotient_eq {u v : P.complex ⟶ Q.complex}
    (h : (HomotopyCategory.quotient C _).map u = (HomotopyCategory.quotient C _).map v)
    (n : ℕ) (α : Ext.{w} Y M n) :
    chainExtAction P Q u M n α = chainExtAction P Q v M n α :=
  chainExtAction_homotopy P Q (HomotopyCategory.homotopyOfEq _ _ h) n α

/-- The native homotopy-class correspondence gives the original native Ext source action. -/
theorem chainExtAction_resolutionHomEquiv (u : P.complex ⟶ Q.complex) (n : ℕ)
    (α : Ext.{w} Y M n) : chainExtAction P Q u M n α =
      (Ext.mk₀ ((resolutionHomEquiv P Q).symm
        ((HomotopyCategory.quotient C _).map u))).comp α (zero_add n) := by
  rw [resolutionHomEquiv_symm_quotient]
  rfl

/-- Degree zero on the original identity reads the earned original base map exactly. -/
theorem chainExtAction_degreeZero_identity (u : P.complex ⟶ Q.complex) :
    chainExtAction P Q u Y 0 (Ext.mk₀ (𝟙 Y)) = Ext.mk₀ (chainBaseMap P Q u) := by
  change (Ext.mk₀ (chainBaseMap P Q u)).comp (Ext.mk₀ (𝟙 Y)) (zero_add 0) = _
  exact Ext.comp_mk₀_id _

/-- One genuine native degree-zero action value detects the original resolution homotopy class. -/
theorem chainExtAction_degreeZero_eq_iff_quotient_eq (u v : P.complex ⟶ Q.complex) :
    chainExtAction P Q u Y 0 (Ext.mk₀ (𝟙 Y)) =
        chainExtAction P Q v Y 0 (Ext.mk₀ (𝟙 Y)) ↔
      (HomotopyCategory.quotient C _).map u = (HomotopyCategory.quotient C _).map v := by
  rw [chainExtAction_degreeZero_identity, chainExtAction_degreeZero_identity]
  constructor
  · intro h
    apply (resolutionHomEquiv P Q).symm.injective
    rw [resolutionHomEquiv_symm_quotient, resolutionHomEquiv_symm_quotient]
    exact (Ext.mk₀_bijective X Y).1 h
  · intro h
    have H := HomotopyCategory.homotopyOfEq _ _ h
    exact congrArg Ext.mk₀ (chainBaseMap_eq_of_homotopy P Q H)

/-- Equality of all native graded actions is precisely equality of the actual homotopy classes. -/
theorem chainExtAction_eq_iff_quotient_eq (u v : P.complex ⟶ Q.complex) :
    (∀ (M : C) (n : ℕ) (α : Ext.{w} Y M n),
      chainExtAction P Q u M n α = chainExtAction P Q v M n α) ↔
        (HomotopyCategory.quotient C _).map u = (HomotopyCategory.quotient C _).map v := by
  constructor
  · intro h
    exact (chainExtAction_degreeZero_eq_iff_quotient_eq P Q u v).1 (h Y 0 (Ext.mk₀ (𝟙 Y)))
  · intro h M n α
    exact chainExtAction_eq_of_quotient_eq P Q h n α

/-- Changing both original models by native augmented identity lifts retains every graded action. -/
theorem chainExtAction_modelComparison (P' : ProjectiveResolution X)
    (Q' : ProjectiveResolution Y) (u : P.complex ⟶ Q.complex) (n : ℕ)
    (α : Ext.{w} Y M n) :
    chainExtAction P' Q'
        (lift (𝟙 X) P' P ≫ u ≫ lift (𝟙 Y) Q Q') M n α =
      chainExtAction P Q u M n α := by
  have hP : chainBaseMap P' P (lift (𝟙 X) P' P) = 𝟙 X := by
    simpa only [liftHom_hom] using chainBaseMap_of_hom P' P (liftHom (𝟙 X) P' P)
  have hQ : chainBaseMap Q Q' (lift (𝟙 Y) Q Q') = 𝟙 Y := by
    simpa only [liftHom_hom] using chainBaseMap_of_hom Q Q' (liftHom (𝟙 Y) Q Q')
  change (Ext.mk₀ (chainBaseMap P' Q'
      (lift (𝟙 X) P' P ≫ u ≫ lift (𝟙 Y) Q Q'))).comp α (zero_add n) =
    (Ext.mk₀ (chainBaseMap P Q u)).comp α (zero_add n)
  rw [chainBaseMap_comp, chainBaseMap_comp, hP, hQ, Category.comp_id, Category.id_comp]

end CategoryTheory.ProjectiveResolution
