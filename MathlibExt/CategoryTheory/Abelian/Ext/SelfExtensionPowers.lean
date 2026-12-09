/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveDimensionShift

/-!
# Yoneda powers of actual self-extensions

An actual short exact self-extension with projective middle object makes
positive Yoneda composition injective. If its original injection has no
retraction, the native extension class is nonzero, and every positive
Yoneda power is nonzero. The first nonzero product is the literal square
of the original class in Ext².

The powers use native degree-indexed Ext composition. No nonzero product,
periodicity equivalence, or global replacement data is supplied as an input.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- A zero native extension class gives a retraction of the original injection,
by the degree-zero native contravariant Ext sequence. -/
theorem retraction_of_extClass_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (he : hS.extClass = 0) : ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁ := by
  have hx : hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (Nat.add_comm 1 0) = 0 := by
    rw [he, Ext.zero_comp]
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁
    (Ext.mk₀ (𝟙 S.X₁)) (Nat.add_comm 1 0) hx
  obtain ⟨r, rfl⟩ := (Ext.mk₀_bijective S.X₂ S.X₁).surjective x
  refine ⟨r, (Ext.mk₀_bijective S.X₁ S.X₁).injective ?_⟩
  simpa only [Ext.mk₀_comp_mk₀] using hx

/-- Absence of a retraction of the actual injection makes the native extension class nonzero. -/
theorem extClass_ne_zero_of_no_retraction {S : ShortComplex C} (hS : S.ShortExact)
    (hn : ¬ ∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁) : hS.extClass ≠ 0 :=
  fun he => hn (retraction_of_extClass_eq_zero hS he)

variable {X P : C} {i : X ⟶ P} {p : P ⟶ X} {hip : i ≫ p = 0}

/-- Degree-indexed native Yoneda powers of the class of the actual short exact self-extension. -/
def selfExtensionPower (hS : (ShortComplex.mk i p hip).ShortExact) :
    (n : ℕ) → Ext X X n
  | 0 => Ext.mk₀ (𝟙 X)
  | n + 1 => (selfExtensionPower hS n).comp hS.extClass rfl

/-- The zero-th power is the actual degree-zero identity. -/
@[simp]
theorem selfExtensionPower_zero (hS : (ShortComplex.mk i p hip).ShortExact) :
    selfExtensionPower hS 0 = Ext.mk₀ (𝟙 X) := rfl

/-- The successor is the literal native Yoneda product with the original class. -/
@[simp]
theorem selfExtensionPower_succ (hS : (ShortComplex.mk i p hip).ShortExact) (n : ℕ) :
    selfExtensionPower hS (n + 1) = (selfExtensionPower hS n).comp hS.extClass rfl := rfl

/-- The first power is the class of the actual original self-extension. -/
@[simp]
theorem selfExtensionPower_one (hS : (ShortComplex.mk i p hip).ShortExact) :
    selfExtensionPower hS 1 = hS.extClass := by
  rw [selfExtensionPower_succ, selfExtensionPower_zero, Ext.mk₀_id_comp]

/-- The second power is the literal native square of the original class. -/
@[simp]
theorem selfExtensionPower_two (hS : (ShortComplex.mk i p hip).ShortExact) :
    selfExtensionPower hS 2 = hS.extClass.comp hS.extClass rfl := by
  rw [selfExtensionPower_succ, selfExtensionPower_one]

/-- Powers compose in the native degree order. -/
theorem selfExtensionPower_add (hS : (ShortComplex.mk i p hip).ShortExact) (m n : ℕ) :
    selfExtensionPower hS (m + n) =
      (selfExtensionPower hS m).comp (selfExtensionPower hS n) rfl := by
  induction n with
  | zero => simp only [Nat.add_zero, selfExtensionPower_zero, Ext.comp_mk₀_id]
  | succ n ih =>
    simp only [Nat.add_succ, selfExtensionPower_succ]
    rw [ih]
    exact Ext.comp_assoc _ _ _ rfl rfl rfl

/-- The same composition law retains an explicitly supplied target degree equality. -/
theorem selfExtensionPower_comp (hS : (ShortComplex.mk i p hip).ShortExact)
    (m n : ℕ) {k : ℕ} (h : m + n = k) :
    (selfExtensionPower hS m).comp (selfExtensionPower hS n) h = selfExtensionPower hS k := by
  subst k
  exact (selfExtensionPower_add hS m n).symm

/-- Left composition with the original class gives the next native power. -/
theorem extClass_comp_selfExtensionPower (hS : (ShortComplex.mk i p hip).ShortExact) (n : ℕ) :
    hS.extClass.comp (selfExtensionPower hS n) (Nat.add_comm 1 n) =
      selfExtensionPower hS (n + 1) := by
  rw [← selfExtensionPower_one hS]
  exact selfExtensionPower_comp hS 1 n (Nat.add_comm 1 n)

/-- Powers of one actual extension class commute, with the degree identification retained. -/
theorem selfExtensionPower_comm (hS : (ShortComplex.mk i p hip).ShortExact) (m n : ℕ) :
    (selfExtensionPower hS m).comp (selfExtensionPower hS n) rfl =
      (selfExtensionPower hS n).comp (selfExtensionPower hS m) (Nat.add_comm n m) := by
  rw [selfExtensionPower_comp, selfExtensionPower_comp]

/-- Positive powers follow the actual projective-middle dimension-shift equivalence. -/
@[simp]
theorem yonedaDimensionShiftEquiv_selfExtensionPower
    (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P] (n : ℕ) :
    yonedaDimensionShiftEquiv hS X n (selfExtensionPower hS (n + 1)) =
      selfExtensionPower hS (n + 2) := by
  rw [yonedaDimensionShiftEquiv_apply]
  exact extClass_comp_selfExtensionPower hS (n + 1)

/-- A nonsplit actual projective-middle self-extension has nonzero powers
in every positive degree. -/
theorem selfExtensionPower_ne_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) (n : ℕ) :
    selfExtensionPower hS (n + 1) ≠ 0 := by
  induction n with
  | zero =>
    simpa only [selfExtensionPower_one] using extClass_ne_zero_of_no_retraction hS hn
  | succ n ih =>
    intro hzero
    have hcomp : hS.extClass.comp (selfExtensionPower hS (n + 1))
        (Nat.add_comm 1 (n + 1)) = 0 :=
      (extClass_comp_selfExtensionPower hS (n + 1)).trans hzero
    exact ih ((yoneda_comp_eq_zero_iff hS X n _).mp hcomp)

/-- The square of the actual original self-extension class is nonzero in Ext². -/
theorem extClass_square_ne_zero (hS : (ShortComplex.mk i p hip).ShortExact)
    [Projective P] (hn : ¬ ∃ r : P ⟶ X, i ≫ r = 𝟙 X) :
    hS.extClass.comp hS.extClass rfl ≠ 0 := by
  simpa only [selfExtensionPower_two] using selfExtensionPower_ne_zero hS hn 1

/-- Postcomposition with the actual injection kills every positive power. -/
theorem selfExtensionPower_comp_injection (hS : (ShortComplex.mk i p hip).ShortExact)
    (n : ℕ) : (selfExtensionPower hS (n + 1)).comp (Ext.mk₀ i) (add_zero (n + 1)) = 0 := by
  rw [selfExtensionPower_succ, Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp,
    Ext.comp_zero]

/-- Precomposition with the actual projection kills every positive power. -/
theorem projection_comp_selfExtensionPower (hS : (ShortComplex.mk i p hip).ShortExact)
    (n : ℕ) : (Ext.mk₀ p).comp (selfExtensionPower hS (n + 1)) (zero_add (n + 1)) = 0 := by
  rw [← extClass_comp_selfExtensionPower hS n]
  exact hS.comp_extClass_assoc _ _

end CategoryTheory.Abelian.Ext
