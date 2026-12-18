/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Two-object periodic chain complexes

Two objects and two maps whose composites vanish determine an alternating
natural-number-indexed chain complex. Its terms and differentials are
constructed with native `ChainComplex.of`; parity charts retain the given
objects and maps without requiring an isomorphism between the two objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory

/-- The two terms and square-zero maps of a two-periodic complex. -/
structure TwoPeriodicComplexData (C : Type u) [Category.{v} C] [HasZeroMorphisms C] where
  P₀ : C
  P₁ : C
  d₀₁ : P₀ ⟶ P₁
  d₁₀ : P₁ ⟶ P₀
  zero₀ : d₀₁ ≫ d₁₀ = 0
  zero₁ : d₁₀ ≫ d₀₁ = 0

attribute [reassoc (attr := simp)] TwoPeriodicComplexData.zero₀ TwoPeriodicComplexData.zero₁

namespace TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (D : TwoPeriodicComplexData C)

/-- The term in degree n is P₀ for even n and P₁ for odd n. -/
def term (n : ℕ) : C := if Even n then D.P₀ else D.P₁

/-- Identification of an even term with P₀. -/
def termIsoEven (n : ℕ) (h : Even n) : D.term n ≅ D.P₀ :=
  eqToIso (by simp only [term, if_pos h])

/-- Identification of an odd term with P₁. -/
def termIsoOdd (n : ℕ) (h : ¬ Even n) : D.term n ≅ D.P₁ :=
  eqToIso (by simp only [term, if_neg h])

/-- The distinguished degree-zero chart. -/
abbrev termIsoZero : D.term 0 ≅ D.P₀ := D.termIsoEven 0 (by simp)

/-- The distinguished degree-one chart. -/
abbrev termIsoOne : D.term 1 ≅ D.P₁ := D.termIsoOdd 1 (by simp)

/-- The differential is d₁₀ when its target is even and d₀₁ when its target is odd. -/
def differential (n : ℕ) : D.term (n + 1) ⟶ D.term n :=
  if h : Even n then
    (D.termIsoOdd (n + 1) (by simpa only [Nat.even_add_one, not_not] using h)).hom ≫
      D.d₁₀ ≫ (D.termIsoEven n h).inv
  else
    (D.termIsoEven (n + 1) (by simpa only [Nat.even_add_one] using h)).hom ≫
      D.d₀₁ ≫ (D.termIsoOdd n h).inv

/-- The original d₁₀ map, expressed in the native term charts. -/
theorem differential_even (n : ℕ) (h : Even n) :
    D.differential n =
      (D.termIsoOdd (n + 1) (by simpa only [Nat.even_add_one, not_not] using h)).hom ≫
        D.d₁₀ ≫ (D.termIsoEven n h).inv := by
  exact dif_pos h

/-- The original d₀₁ map, expressed in the native term charts. -/
theorem differential_odd (n : ℕ) (h : ¬ Even n) :
    D.differential n =
      (D.termIsoEven (n + 1) (by simpa only [Nat.even_add_one] using h)).hom ≫
        D.d₀₁ ≫ (D.termIsoOdd n h).inv := by
  exact dif_neg h

/-- Consecutive differentials compose to zero by the two given square-zero laws. -/
@[reassoc (attr := simp)]
theorem differential_squared (n : ℕ) : D.differential (n + 1) ≫ D.differential n = 0 := by
  by_cases h : Even n
  · have h' : ¬ Even (n + 1) := by
      simpa only [Nat.even_add_one, not_not] using h
    rw [D.differential_odd (n + 1) h', D.differential_even n h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, D.zero₀_assoc, comp_zero, zero_comp]
  · have h' : Even (n + 1) := by simpa only [Nat.even_add_one] using h
    rw [D.differential_even (n + 1) h', D.differential_odd n h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, D.zero₁_assoc, comp_zero, zero_comp]

/-- The native alternating chain complex on the two given objects. -/
def complex : ChainComplex C ℕ :=
  ChainComplex.of D.term D.differential D.differential_squared

@[simp]
theorem complex_X (n : ℕ) : D.complex.X n = D.term n := rfl

@[simp]
theorem complex_d (n : ℕ) : D.complex.d (n + 1) n = D.differential n :=
  ChainComplex.of_d _ _ _

@[simp]
theorem complex_d_ne (i j : ℕ) (h : i ≠ j + 1) : D.complex.d i j = 0 :=
  ChainComplex.of_d_ne _ _ h

/-- An even-target differential has the given d₁₀ coefficient. -/
@[reassoc]
theorem complex_d_even (n : ℕ) (h : Even n) :
    D.complex.d (n + 1) n ≫ (D.termIsoEven n h).hom =
      (D.termIsoOdd (n + 1) (by simpa only [Nat.even_add_one, not_not] using h)).hom ≫
        D.d₁₀ := by
  rw [D.complex_d, D.differential_even n h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- An odd-target differential has the given d₀₁ coefficient. -/
@[reassoc]
theorem complex_d_odd (n : ℕ) (h : ¬ Even n) :
    D.complex.d (n + 1) n ≫ (D.termIsoOdd n h).hom =
      (D.termIsoEven (n + 1) (by simpa only [Nat.even_add_one] using h)).hom ≫
        D.d₀₁ := by
  rw [D.complex_d, D.differential_odd n h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The beginning of the complex retains the given d₁₀. -/
@[reassoc]
theorem complex_d_one_zero : D.complex.d 1 0 ≫ D.termIsoZero.hom =
    D.termIsoOne.hom ≫ D.d₁₀ := D.complex_d_even 0 (by simp)

/-- The second differential retains the given d₀₁. -/
@[reassoc]
theorem complex_d_two_one : D.complex.d 2 1 ≫ D.termIsoOne.hom =
    (D.termIsoEven 2 (by simp)).hom ≫ D.d₀₁ := D.complex_d_odd 1 (by simp)

/-- Translation by two preserves the term object. -/
def termPeriodIso (n : ℕ) : D.term (n + 2) ≅ D.term n :=
  eqToIso (by simp [term, Nat.even_add])

/-- The two-periodic chart retains the even term chart. -/
@[reassoc]
theorem termPeriodIso_even (n : ℕ) (h : Even n) :
    (D.termPeriodIso n).hom ≫ (D.termIsoEven n h).hom =
      (D.termIsoEven (n + 2) (by simpa [Nat.even_add] using h)).hom := by
  simp only [termPeriodIso, termIsoEven, eqToIso.hom, eqToHom_trans]

/-- The two-periodic chart retains the odd term chart. -/
@[reassoc]
theorem termPeriodIso_odd (n : ℕ) (h : ¬ Even n) :
    (D.termPeriodIso n).hom ≫ (D.termIsoOdd n h).hom =
      (D.termIsoOdd (n + 2) (by simpa [Nat.even_add] using h)).hom := by
  simp only [termPeriodIso, termIsoOdd, eqToIso.hom, eqToHom_trans]

/-- Translation by two retains the original periodic differential. -/
@[reassoc]
theorem termPeriodIso_differential (n : ℕ) :
    (D.termPeriodIso (n + 1)).hom ≫ D.differential n =
      D.differential (n + 2) ≫ (D.termPeriodIso n).hom := by
  by_cases h : Even n
  · have h₁ : ¬ Even (n + 1) := by
      simpa only [Nat.even_add_one, not_not] using h
    have h₂ : Even (n + 2) := by simpa [Nat.even_add] using h
    apply (cancel_mono (D.termIsoEven n h).hom).1
    rw [D.differential_even n h, D.differential_even (n + 2) h₂]
    simp only [Category.assoc, D.termPeriodIso_even n h,
      D.termPeriodIso_odd_assoc (n + 1) h₁, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  · have h₁ : Even (n + 1) := by simpa only [Nat.even_add_one] using h
    have h₂ : ¬ Even (n + 2) := by simpa [Nat.even_add] using h
    apply (cancel_mono (D.termIsoOdd n h).hom).1
    rw [D.differential_odd n h, D.differential_odd (n + 2) h₂]
    simp only [Category.assoc, D.termPeriodIso_odd n h,
      D.termPeriodIso_even_assoc (n + 1) h₁, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]

end TwoPeriodicComplexData
end CategoryTheory
