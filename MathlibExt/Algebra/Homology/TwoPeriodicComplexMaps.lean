/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexData

/-!
# Maps between two-object periodic complexes

A pair of term maps commuting with both periodic differentials induces a
native chain map. Identity and composition are proved on the given term
maps through the same parity charts used to construct the complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable (D E : TwoPeriodicComplexData C)

/-- Compatible maps of the two terms of periodic data. -/
structure Hom where
  f₀ : D.P₀ ⟶ E.P₀
  f₁ : D.P₁ ⟶ E.P₁
  comm₀₁ : D.d₀₁ ≫ f₁ = f₀ ≫ E.d₀₁
  comm₁₀ : D.d₁₀ ≫ f₀ = f₁ ≫ E.d₁₀

attribute [reassoc] Hom.comm₀₁ Hom.comm₁₀

namespace Hom

variable {D E} {L : TwoPeriodicComplexData C}

@[ext]
theorem ext {φ ψ : Hom D E} (h₀ : φ.f₀ = ψ.f₀) (h₁ : φ.f₁ = ψ.f₁) : φ = ψ := by
  cases φ
  cases ψ
  cases h₀
  cases h₁
  rfl

/-- The identity pair of term maps. -/
def id (D : TwoPeriodicComplexData C) : Hom D D where
  f₀ := 𝟙 _
  f₁ := 𝟙 _
  comm₀₁ := by simp
  comm₁₀ := by simp

/-- Composition of compatible term maps. -/
def comp (φ : Hom D E) (ψ : Hom E L) : Hom D L where
  f₀ := φ.f₀ ≫ ψ.f₀
  f₁ := φ.f₁ ≫ ψ.f₁
  comm₀₁ := by rw [← Category.assoc, φ.comm₀₁, Category.assoc, ψ.comm₀₁, ← Category.assoc]
  comm₁₀ := by rw [← Category.assoc, φ.comm₁₀, Category.assoc, ψ.comm₁₀, ← Category.assoc]

@[simp]
theorem id_f₀ (D : TwoPeriodicComplexData C) : (id D).f₀ = 𝟙 _ := rfl

@[simp]
theorem id_f₁ (D : TwoPeriodicComplexData C) : (id D).f₁ = 𝟙 _ := rfl

@[simp]
theorem comp_f₀ (φ : Hom D E) (ψ : Hom E L) : (φ.comp ψ).f₀ = φ.f₀ ≫ ψ.f₀ := rfl

@[simp]
theorem comp_f₁ (φ : Hom D E) (ψ : Hom E L) : (φ.comp ψ).f₁ = φ.f₁ ≫ ψ.f₁ := rfl

@[simp]
theorem id_comp (φ : Hom D E) : (id D).comp φ = φ := by ext <;> simp

@[simp]
theorem comp_id (φ : Hom D E) : φ.comp (id E) = φ := by ext <;> simp

theorem comp_assoc {M : TwoPeriodicComplexData C}
    (φ : Hom D E) (ψ : Hom E L) (χ : Hom L M) :
    (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by ext <;> simp [Category.assoc]

/-- The induced map in a given chain degree. -/
def termMap (φ : Hom D E) (n : ℕ) : D.term n ⟶ E.term n :=
  if h : Even n then
    (D.termIsoEven n h).hom ≫ φ.f₀ ≫ (E.termIsoEven n h).inv
  else
    (D.termIsoOdd n h).hom ≫ φ.f₁ ≫ (E.termIsoOdd n h).inv

/-- The degree-even component uses f₀. -/
theorem termMap_even (φ : Hom D E) (n : ℕ) (h : Even n) :
    φ.termMap n = (D.termIsoEven n h).hom ≫ φ.f₀ ≫ (E.termIsoEven n h).inv :=
  dif_pos h

/-- The degree-odd component uses f₁. -/
theorem termMap_odd (φ : Hom D E) (n : ℕ) (h : ¬ Even n) :
    φ.termMap n = (D.termIsoOdd n h).hom ≫ φ.f₁ ≫ (E.termIsoOdd n h).inv :=
  dif_neg h

/-- Compatibility with the constructed native differential. -/
@[reassoc]
theorem termMap_comm (φ : Hom D E) (n : ℕ) :
    φ.termMap (n + 1) ≫ E.complex.d (n + 1) n =
      D.complex.d (n + 1) n ≫ φ.termMap n := by
  by_cases h : Even n
  · have h' : ¬ Even (n + 1) := by
      simpa only [Nat.even_add_one, not_not] using h
    rw [φ.termMap_odd (n + 1) h', φ.termMap_even n h,
      E.complex_d, D.complex_d, E.differential_even n h, D.differential_even n h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, φ.comm₁₀_assoc]
  · have h' : Even (n + 1) := by simpa only [Nat.even_add_one] using h
    rw [φ.termMap_even (n + 1) h', φ.termMap_odd n h,
      E.complex_d, D.complex_d, E.differential_odd n h, D.differential_odd n h]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, φ.comm₀₁_assoc]

/-- The native chain map induced by the given compatible pair. -/
def complexMap (φ : Hom D E) : D.complex ⟶ E.complex :=
  ChainComplex.ofHom φ.termMap φ.termMap_comm

@[simp]
theorem complexMap_f (φ : Hom D E) (n : ℕ) : φ.complexMap.f n = φ.termMap n := rfl

/-- Every even-degree component retains the original f₀ map. -/
@[reassoc]
theorem complexMap_even (φ : Hom D E) (n : ℕ) (h : Even n) :
    φ.complexMap.f n ≫ (E.termIsoEven n h).hom =
      (D.termIsoEven n h).hom ≫ φ.f₀ := by
  rw [complexMap_f, φ.termMap_even n h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Every odd-degree component retains the original f₁ map. -/
@[reassoc]
theorem complexMap_odd (φ : Hom D E) (n : ℕ) (h : ¬ Even n) :
    φ.complexMap.f n ≫ (E.termIsoOdd n h).hom =
      (D.termIsoOdd n h).hom ≫ φ.f₁ := by
  rw [complexMap_f, φ.termMap_odd n h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The two original degree-zero maps commute through the zero-term charts. -/
@[reassoc]
theorem complexMap_f_zero (φ : Hom D E) :
    φ.complexMap.f 0 ≫ E.termIsoZero.hom = D.termIsoZero.hom ≫ φ.f₀ := by
  rw [complexMap_f, φ.termMap_even 0 (by simp)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The two original degree-one maps commute through the one-term charts. -/
@[reassoc]
theorem complexMap_f_one (φ : Hom D E) :
    φ.complexMap.f 1 ≫ E.termIsoOne.hom = D.termIsoOne.hom ≫ φ.f₁ := by
  rw [complexMap_f, φ.termMap_odd 1 (by simp)]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[simp]
theorem complexMap_id (D : TwoPeriodicComplexData C) : (id D).complexMap = 𝟙 D.complex := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases h : Even n
  · simp only [complexMap_f, termMap_even _ _ h, id_f₀, Category.id_comp,
      Iso.hom_inv_id, HomologicalComplex.id_f]
  · simp only [complexMap_f, termMap_odd _ _ h, id_f₁, Category.id_comp,
      Iso.hom_inv_id, HomologicalComplex.id_f]

@[simp]
theorem complexMap_comp (φ : Hom D E) (ψ : Hom E L) :
    (φ.comp ψ).complexMap = φ.complexMap ≫ ψ.complexMap := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases h : Even n
  · simp only [complexMap_f, termMap_even _ _ h, comp_f₀, HomologicalComplex.comp_f,
      Category.assoc, Iso.inv_hom_id_assoc]
  · simp only [complexMap_f, termMap_odd _ _ h, comp_f₁, HomologicalComplex.comp_f,
      Category.assoc, Iso.inv_hom_id_assoc]

end Hom
end CategoryTheory.TwoPeriodicComplexData
