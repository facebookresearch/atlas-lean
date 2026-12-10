/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.SelfExtensionPowers

/-!
# Iterated positive Ext periodicity from actual self-extensions

An actual self-extension with projective middle term gives additive
periodicity in every positive Ext degree. Its iterates are built from the
native positive dimension-shift equivalences. Their literal value is
composition with the corresponding native Yoneda power.

Coefficient naturality and zero reflection hold for every iterate. No
nonzero higher product or given periodicity equivalence enters the input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {X P : C} {i : X ⟶ P} {p : P ⟶ X} {hip : i ≫ p = 0}

/-- The actual positive self-extension dimension shift is an additive equivalence. -/
abbrev selfExtensionShift (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n : ℕ) : Ext X Y (n + 1) ≃+ Ext X Y (n + 2) :=
  yonedaDimensionShiftEquiv hS Y n

/-- Iterated positive periodicity, constructed from the actual dimension shifts. -/
def selfPeriodicityEquiv (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n : ℕ) :
    (m : ℕ) → Ext X Y (n + 1) ≃+ Ext X Y (n + m + 1)
  | 0 => AddEquiv.refl _
  | m + 1 => (selfPeriodicityEquiv hS Y n m).trans (selfExtensionShift hS Y (n + m))

/-- Zero iterations retain the actual Ext group. -/
@[simp]
theorem selfPeriodicityEquiv_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n : ℕ) : selfPeriodicityEquiv hS Y n 0 = AddEquiv.refl _ := rfl

/-- A successor iteration is the original extension-class boundary after the previous iterate. -/
@[simp]
theorem selfPeriodicityEquiv_succ_apply (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) (x : Ext X Y (n + 1)) :
    selfPeriodicityEquiv hS Y n (m + 1) x =
      hS.extClass.comp (selfPeriodicityEquiv hS Y n m x)
        (Nat.add_comm 1 (n + m + 1)) := by
  change selfExtensionShift hS Y (n + m) (selfPeriodicityEquiv hS Y n m x) = _
  exact yonedaDimensionShiftEquiv_apply hS Y (n + m) _

/-- The degree identification for composing a power of degree m with positive Ext degree n+1. -/
theorem selfPeriodicityDegree (n m : ℕ) : m + (n + 1) = n + m + 1 :=
  (Nat.add_comm m (n + 1)).trans (Nat.add_right_comm n 1 m)

/-- Every iterate is the literal native composition with the corresponding Yoneda power. -/
theorem selfPeriodicityEquiv_apply (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) (x : Ext X Y (n + 1)) :
    selfPeriodicityEquiv hS Y n m x =
      (selfExtensionPower hS m).comp x (selfPeriodicityDegree n m) := by
  induction m with
  | zero =>
    change x = (Ext.mk₀ (𝟙 X)).comp x (zero_add (n + 1))
    exact (Ext.mk₀_id_comp x).symm
  | succ m ih =>
    rw [selfPeriodicityEquiv_succ_apply, ih]
    have hsum : 1 + m + (n + 1) = n + (m + 1) + 1 := by
      calc
        _ = (m + 1) + (n + 1) :=
          congrArg (fun a => a + (n + 1)) (Nat.add_comm 1 m)
        _ = (n + 1) + (m + 1) := Nat.add_comm _ _
        _ = n + (m + 1) + 1 := Nat.add_right_comm n 1 (m + 1)
    have h := Ext.comp_assoc hS.extClass (selfExtensionPower hS m) x
      (Nat.add_comm 1 m) (selfPeriodicityDegree n m) hsum
    rw [extClass_comp_selfExtensionPower] at h
    exact h.symm

/-- The inverse iterate produces an actual preimage under the native Yoneda power. -/
@[simp]
theorem selfPeriodicityEquiv_power_comp_symm (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) (x : Ext X Y (n + m + 1)) :
    (selfExtensionPower hS m).comp ((selfPeriodicityEquiv hS Y n m).symm x)
        (selfPeriodicityDegree n m) = x := by
  rw [← selfPeriodicityEquiv_apply]
  exact (selfPeriodicityEquiv hS Y n m).apply_symm_apply x

/-- Positive precomposition by any native Yoneda power is injective. -/
theorem selfExtensionPower_precomp_injective (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) :
    Function.Injective ((selfExtensionPower hS m).precomp Y (selfPeriodicityDegree n m)) := by
  intro x y hxy
  apply (selfPeriodicityEquiv hS Y n m).injective
  simpa only [selfPeriodicityEquiv_apply] using hxy

/-- Positive precomposition by any native Yoneda power is surjective. -/
theorem selfExtensionPower_precomp_surjective (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) :
    Function.Surjective ((selfExtensionPower hS m).precomp Y (selfPeriodicityDegree n m)) := by
  intro x
  exact ⟨(selfPeriodicityEquiv hS Y n m).symm x,
    selfPeriodicityEquiv_power_comp_symm hS Y n m x⟩

/-- Positive composition with a native Yoneda power reflects zero. -/
@[simp]
theorem selfExtensionPower_comp_eq_zero_iff (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) (x : Ext X Y (n + 1)) :
    (selfExtensionPower hS m).comp x (selfPeriodicityDegree n m) = 0 ↔ x = 0 := by
  rw [← selfPeriodicityEquiv_apply]
  exact (selfPeriodicityEquiv hS Y n m).map_eq_zero_iff

/-- Every iterate preserves every actual coefficient map. -/
theorem selfPeriodicityEquiv_coefficient_naturality (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] {Y Y' : C} (g : Y ⟶ Y') (n m : ℕ) (x : Ext X Y (n + 1)) :
    selfPeriodicityEquiv hS Y' n m (x.comp (Ext.mk₀ g) (add_zero (n + 1))) =
      (selfPeriodicityEquiv hS Y n m x).comp (Ext.mk₀ g) (add_zero (n + m + 1)) := by
  rw [selfPeriodicityEquiv_apply, selfPeriodicityEquiv_apply]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- The full iterated periodicity is an isomorphism of actual coefficient Ext functors. -/
def selfPeriodicityNatIso (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (n m : ℕ) : extFunctorObj X (n + 1) ≅ extFunctorObj X (n + m + 1) :=
  NatIso.ofComponents (fun Y => (selfPeriodicityEquiv hS Y n m).toAddCommGrpIso)
    (fun {_ _} g => by
      ext x
      exact selfPeriodicityEquiv_coefficient_naturality hS g n m x)

/-- The coefficient natural isomorphism has the original additive iterate as its map. -/
@[simp]
theorem selfPeriodicityNatIso_hom_app_apply (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (Y : C) (n m : ℕ) (x : Ext X Y (n + 1)) :
    ((selfPeriodicityNatIso hS n m).hom.app Y).hom x = selfPeriodicityEquiv hS Y n m x := rfl

/-- Zero-step periodicity is the identity natural isomorphism on the actual Ext functor. -/
@[simp]
theorem selfPeriodicityNatIso_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (n : ℕ) : selfPeriodicityNatIso hS n 0 = Iso.refl (extFunctorObj X (n + 1)) := by
  apply Iso.ext
  ext Y x
  rfl

/-- Successive actual periodicity agrees with composition of the
coefficient natural isomorphisms. -/
theorem selfPeriodicityNatIso_succ (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (n m : ℕ) :
    selfPeriodicityNatIso hS n (m + 1) =
      selfPeriodicityNatIso hS n m ≪≫ yonedaDimensionShiftNatIso hS (n + m) := by
  apply Iso.ext
  ext Y x
  change selfPeriodicityEquiv hS Y n (m + 1) x =
    (yonedaDimensionShiftIso hS Y (n + m)).hom.hom (selfPeriodicityEquiv hS Y n m x)
  rw [selfPeriodicityEquiv_succ_apply, yonedaDimensionShiftIso_hom]
  rfl

/-- Inverse iterated coefficient naturality retains the actual coefficient morphism. -/
@[reassoc]
theorem selfPeriodicityNatIso_inv_naturality (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] {Y Y' : C} (g : Y ⟶ Y') (n m : ℕ) :
    (extFunctorObj X (n + m + 1)).map g ≫ (selfPeriodicityNatIso hS n m).inv.app Y' =
      (selfPeriodicityNatIso hS n m).inv.app Y ≫ (extFunctorObj X (n + 1)).map g :=
  (selfPeriodicityNatIso hS n m).inv.naturality g

/-- The first original class follows every actual iterate through its native Yoneda powers. -/
theorem selfPeriodicityEquiv_extClass (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (m : ℕ) :
    selfPeriodicityEquiv hS X 0 m hS.extClass = selfExtensionPower hS (0 + m + 1) := by
  rw [selfPeriodicityEquiv_apply, ← selfExtensionPower_one hS]
  exact selfExtensionPower_comp hS m 1 (selfPeriodicityDegree 0 m)

end CategoryTheory.Abelian.Ext
