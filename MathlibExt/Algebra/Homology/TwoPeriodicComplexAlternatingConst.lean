/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicComplexMaps
public import Mathlib.Algebra.Homology.AlternatingConst

/-!
# Comparison with the native alternating constant complex

When the two given objects coincide, the two-object construction is
identified with Mathlib's native alternating constant complex. This is a
comparison with that existing constructor, retaining both endomorphisms
and all compatible term maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- Endomorphisms are viewed as two-object data with the same object in both parities. -/
def ofEndomorphisms (P : C) (d₀₁ d₁₀ : P ⟶ P)
    (w₀ : d₀₁ ≫ d₁₀ = 0) (w₁ : d₁₀ ≫ d₀₁ = 0) : TwoPeriodicComplexData C where
  P₀ := P
  P₁ := P
  d₀₁ := d₀₁
  d₁₀ := d₁₀
  zero₀ := w₀
  zero₁ := w₁

/-- The constant-term chart uses the identical original object. -/
def constantTermIso (P : C) (d₀₁ d₁₀ : P ⟶ P)
    (w₀ : d₀₁ ≫ d₁₀ = 0) (w₁ : d₁₀ ≫ d₀₁ = 0) (n : ℕ) :
    (ofEndomorphisms P d₀₁ d₁₀ w₀ w₁).term n ≅ P :=
  eqToIso (by simp only [term, ofEndomorphisms, ite_self])

/-- The common-object case is the native alternating constant complex. -/
def alternatingConstIso (P : C) (d₀₁ d₁₀ : P ⟶ P)
    (w₀ : d₀₁ ≫ d₁₀ = 0) (w₁ : d₁₀ ≫ d₀₁ = 0) :
    (ofEndomorphisms P d₀₁ d₁₀ w₀ w₁).complex ≅
      HomologicalComplex.alternatingConst P w₀ w₁
        (fun _ _ => ComplexShape.down_nat_odd_add) :=
  HomologicalComplex.Hom.isoOfComponents (constantTermIso P d₀₁ d₁₀ w₀ w₁)
    (fun i j hij => by
      simp only [ComplexShape.down_Rel] at hij
      subst i
      by_cases h : Even j
      · simp [complex, ChainComplex.of_d, differential, Nat.even_add_one, h,
          ofEndomorphisms, termIsoEven, termIsoOdd, term, constantTermIso,
          HomologicalComplex.alternatingConst]
      · simp [complex, ChainComplex.of_d, differential, Nat.even_add_one, h,
          ofEndomorphisms, termIsoEven, termIsoOdd, term, constantTermIso,
          HomologicalComplex.alternatingConst])

/-- The native alternating complex has the original term-map pair when it is constant. -/
def constantHom {P Q : C} {d₀₁ d₁₀ : P ⟶ P} {e₀₁ e₁₀ : Q ⟶ Q}
    (w₀ : d₀₁ ≫ d₁₀ = 0) (w₁ : d₁₀ ≫ d₀₁ = 0)
    (v₀ : e₀₁ ≫ e₁₀ = 0) (v₁ : e₁₀ ≫ e₀₁ = 0)
    (f : P ⟶ Q) (h₀₁ : d₀₁ ≫ f = f ≫ e₀₁) (h₁₀ : d₁₀ ≫ f = f ≫ e₁₀) :
    Hom (ofEndomorphisms P d₀₁ d₁₀ w₀ w₁) (ofEndomorphisms Q e₀₁ e₁₀ v₀ v₁) where
  f₀ := f
  f₁ := f
  comm₀₁ := h₀₁
  comm₁₀ := h₁₀

/-- Every component of the constant native comparison retains f. -/
@[reassoc]
theorem constantHom_component {P Q : C} {d₀₁ d₁₀ : P ⟶ P} {e₀₁ e₁₀ : Q ⟶ Q}
    (w₀ : d₀₁ ≫ d₁₀ = 0) (w₁ : d₁₀ ≫ d₀₁ = 0)
    (v₀ : e₀₁ ≫ e₁₀ = 0) (v₁ : e₁₀ ≫ e₀₁ = 0)
    (f : P ⟶ Q) (h₀₁ : d₀₁ ≫ f = f ≫ e₀₁) (h₁₀ : d₁₀ ≫ f = f ≫ e₁₀) (n : ℕ) :
    (constantHom w₀ w₁ v₀ v₁ f h₀₁ h₁₀).complexMap.f n ≫
        (constantTermIso Q e₀₁ e₁₀ v₀ v₁ n).hom =
      (constantTermIso P d₀₁ d₁₀ w₀ w₁ n).hom ≫ f := by
  by_cases h : Even n
  · simp [Hom.complexMap_f, Hom.termMap_even _ _ h, constantHom, constantTermIso,
      termIsoEven, term, ofEndomorphisms]
  · simp [Hom.complexMap_f, Hom.termMap_odd _ _ h, constantHom, constantTermIso,
      termIsoOdd, term, ofEndomorphisms]

end CategoryTheory.TwoPeriodicComplexData
