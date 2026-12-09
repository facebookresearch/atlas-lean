/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPeriodicity

/-!
# Naturality and representation independence of Ext periodicity

An actual map of short exact self-extensions with the same map on both
endpoints intertwines every native Yoneda power. Thus it intertwines
the positive periodicity equivalences through the actual source Ext maps.
Coefficient maps can be changed independently.

An actual map that is the identity on both endpoints identifies the
periodicity constructions of the two middle-object presentations. This
is an earned choice-independence result, not uniqueness of all extensions.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X P X' P' : C} {i : X ⟶ P} {p : P ⟶ X} {hip : i ≫ p = 0}
  {i' : X' ⟶ P'} {p' : P' ⟶ X'} {hip' : i' ≫ p' = 0}

/-- Actual maps of self-extensions intertwine every native Yoneda power. -/
theorem selfExtensionPower_naturality
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk i' p' hip').ShortExact)
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk i' p' hip')
    (hφ : φ.τ₁ = φ.τ₃) (n : ℕ) :
    (selfExtensionPower hS n).comp (Ext.mk₀ φ.τ₃) (add_zero n) =
      (Ext.mk₀ φ.τ₃).comp (selfExtensionPower hT n) (zero_add n) := by
  have he : hS.extClass.comp (Ext.mk₀ φ.τ₃) (add_zero 1) =
      (Ext.mk₀ φ.τ₃).comp hT.extClass (zero_add 1) := by
    simpa only [hφ] using ShortComplex.ShortExact.extClass_naturality hS hT φ
  induction n with
  | zero => simp only [selfExtensionPower_zero, Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ n ih =>
    rw [selfExtensionPower_succ, selfExtensionPower_succ,
      Ext.comp_assoc_of_third_deg_zero, he]
    calc
      _ = ((selfExtensionPower hS n).comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp
          hT.extClass rfl := (Ext.comp_assoc_of_second_deg_zero _ _ _ rfl).symm
      _ = ((Ext.mk₀ φ.τ₃).comp (selfExtensionPower hT n) (zero_add n)).comp
          hT.extClass rfl := by rw [ih]
      _ = _ := Ext.comp_assoc _ _ _ (zero_add n) rfl (by simp)

/-- Actual maps of projective-middle self-extensions preserve the iterated
periodicity source map. -/
theorem selfPeriodicityEquiv_sequence_naturality
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk i' p' hip').ShortExact) [Projective P] [Projective P']
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk i' p' hip')
    (hφ : φ.τ₁ = φ.τ₃) (Y : C) (n m : ℕ) (x : Ext X' Y (n + 1)) :
    selfPeriodicityEquiv hS Y n m ((Ext.mk₀ φ.τ₃).comp x (zero_add (n + 1))) =
      (Ext.mk₀ φ.τ₃).comp (selfPeriodicityEquiv hT Y n m x) (zero_add (n + m + 1)) := by
  rw [selfPeriodicityEquiv_apply, selfPeriodicityEquiv_apply]
  calc
    _ = ((selfExtensionPower hS m).comp (Ext.mk₀ φ.τ₃) (add_zero m)).comp x
        (selfPeriodicityDegree n m) := (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm
    _ = ((Ext.mk₀ φ.τ₃).comp (selfExtensionPower hT m) (zero_add m)).comp x
        (selfPeriodicityDegree n m) := by rw [selfExtensionPower_naturality hS hT φ hφ]
    _ = _ := Ext.comp_assoc _ _ _ (zero_add m) (selfPeriodicityDegree n m)
      (by simpa only [zero_add] using selfPeriodicityDegree n m)

/-- The natural coefficient functor comparison retains the actual sequence source morphism. -/
@[reassoc]
theorem selfPeriodicityNatIso_sequence_naturality
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk i' p' hip').ShortExact) [Projective P] [Projective P']
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk i' p' hip')
    (hφ : φ.τ₁ = φ.τ₃) (Y : C) (n m : ℕ) :
    AddCommGrpCat.ofHom ((Ext.mk₀ φ.τ₃).precomp Y (zero_add (n + 1))) ≫
        (selfPeriodicityNatIso hS n m).hom.app Y =
      (selfPeriodicityNatIso hT n m).hom.app Y ≫
        AddCommGrpCat.ofHom ((Ext.mk₀ φ.τ₃).precomp Y (zero_add (n + m + 1))) := by
  ext x
  exact selfPeriodicityEquiv_sequence_naturality hS hT φ hφ Y n m x

/-- Both the self-extension representation and the coefficient object may change simultaneously. -/
theorem selfPeriodicityEquiv_mixed_naturality
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk i' p' hip').ShortExact) [Projective P] [Projective P']
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk i' p' hip')
    (hφ : φ.τ₁ = φ.τ₃) {Y Y' : C} (g : Y ⟶ Y')
    (n m : ℕ) (x : Ext X' Y (n + 1)) :
    selfPeriodicityEquiv hS Y' n m
        (((Ext.mk₀ φ.τ₃).comp x (zero_add (n + 1))).comp (Ext.mk₀ g) (add_zero (n + 1))) =
      ((Ext.mk₀ φ.τ₃).comp (selfPeriodicityEquiv hT Y n m x)
        (zero_add (n + m + 1))).comp (Ext.mk₀ g) (add_zero (n + m + 1)) := by
  rw [selfPeriodicityEquiv_coefficient_naturality,
    selfPeriodicityEquiv_sequence_naturality hS hT φ hφ]

section SameEndpoints

variable {Q : C} {j : X ⟶ Q} {q : Q ⟶ X} {hjq : j ≫ q = 0}

/-- An actual map with identity endpoints identifies every native Yoneda power. -/
theorem selfExtensionPower_eq_of_identity_endpoints
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk j q hjq).ShortExact)
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk j q hjq)
    (h₁ : φ.τ₁ = 𝟙 X) (h₃ : φ.τ₃ = 𝟙 X) (n : ℕ) :
    selfExtensionPower hS n = selfExtensionPower hT n := by
  have h := selfExtensionPower_naturality hS hT φ (h₁.trans h₃.symm) n
  simpa only [h₃, Ext.mk₀_id_comp, Ext.comp_mk₀_id] using h

/-- Actual identity-endpoint comparison maps earn independence of the full additive iterate. -/
theorem selfPeriodicityEquiv_eq_of_identity_endpoints
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk j q hjq).ShortExact) [Projective P] [Projective Q]
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk j q hjq)
    (h₁ : φ.τ₁ = 𝟙 X) (h₃ : φ.τ₃ = 𝟙 X) (Y : C) (n m : ℕ) :
    selfPeriodicityEquiv hS Y n m = selfPeriodicityEquiv hT Y n m := by
  apply AddEquiv.ext
  intro x
  rw [selfPeriodicityEquiv_apply, selfPeriodicityEquiv_apply,
    selfExtensionPower_eq_of_identity_endpoints hS hT φ h₁ h₃]

/-- The complete coefficient natural isomorphism is independent of the
actual middle presentation. -/
theorem selfPeriodicityNatIso_eq_of_identity_endpoints
    (hS : (ShortComplex.mk i p hip).ShortExact)
    (hT : (ShortComplex.mk j q hjq).ShortExact) [Projective P] [Projective Q]
    (φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk j q hjq)
    (h₁ : φ.τ₁ = 𝟙 X) (h₃ : φ.τ₃ = 𝟙 X) (n m : ℕ) :
    selfPeriodicityNatIso hS n m = selfPeriodicityNatIso hT n m := by
  apply Iso.ext
  ext Y x
  change selfPeriodicityEquiv hS Y n m x = selfPeriodicityEquiv hT Y n m x
  rw [selfPeriodicityEquiv_eq_of_identity_endpoints hS hT φ h₁ h₃]

end SameEndpoints

end CategoryTheory.Abelian.Ext
