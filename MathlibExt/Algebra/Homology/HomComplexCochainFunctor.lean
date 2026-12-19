/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Faithful functor readers of native Hom cochains

A faithful additive functor is injective on native homogeneous cochains.
It preserves and reflects their vanishing and closedness through the
native Hom differential map law.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v u' v'

open CategoryTheory

namespace CochainComplex.HomComplex.Cochain

variable {V : Type u} [Category.{v} V] [Preadditive V]
  {W : Type u'} [Category.{v'} W] [Preadditive W]
  {C C' A B : CochainComplex V ℤ} {n : ℤ}
  (Φ : V ⥤ W) [Φ.Additive]

/-- A faithful additive functor is injective on the native homogeneous cochains. -/
theorem mapFunctor_injective [Φ.Faithful] :
    Function.Injective (fun f : Cochain C A n => f.map Φ) := by
  intro f g h
  apply Cochain.ext
  intro p q hpq
  apply Φ.map_injective
  simpa only [Cochain.map_v] using Cochain.congr_v h p q hpq

/-- Native functor mapping preserves and reflects vanishing. -/
theorem mapFunctor_eq_zero_iff [Φ.Faithful] (f : Cochain C A n) :
    f.map Φ = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply mapFunctor_injective Φ
    simpa only [Cochain.map_zero] using h
  · rintro rfl
    simp only [Cochain.map_zero]

/-- Closedness is reflected using the native Hom differential map law. -/
theorem mapFunctor_δ_eq_zero_iff [Φ.Faithful] (f : Cochain C A n) (m : ℤ) :
    HomComplex.δ n m (f.map Φ) = 0 ↔ HomComplex.δ n m f = 0 := by
  rw [HomComplex.δ_map]
  exact mapFunctor_eq_zero_iff Φ (HomComplex.δ n m f)

end CochainComplex.HomComplex.Cochain
