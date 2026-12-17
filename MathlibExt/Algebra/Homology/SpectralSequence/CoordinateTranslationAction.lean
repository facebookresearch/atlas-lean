/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.Algebra.Homology.SpectralSequence.CoordinateTranslationCoherence
import Mathlib.Tactic

/-! # Group-action coherence of actual native coordinate translation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

universe u v

namespace CategoryTheory.SpectralSequence

open Category Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  {w : ℤ → ℤ × ℤ} {r₀ : ℤ}

/-- The two sum displacements differ only by their native additive associator. -/
def coordinateTranslateAssociatorIso
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s t u : ℤ × ℤ) :
    coordinateTranslate E ((s + t) + u) ≅ coordinateTranslate E (s + (t + u)) :=
  eqToIso (by rw [add_assoc])

/-- Two successive native sum comparisons satisfy the actual three-translation law. -/
theorem coordinateTranslateAddIso_associativity
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s t u : ℤ × ℤ) :
    coordinateTranslateMap (coordinateTranslateAddIso E s t).hom u ≫
        (coordinateTranslateAddIso E (s + t) u).hom ≫
          (coordinateTranslateAssociatorIso E s t u).hom =
      (coordinateTranslateAddIso (coordinateTranslate E s) t u).hom ≫
        (coordinateTranslateAddIso E s (t + u)).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  ext p
  dsimp [coordinateTranslateMap, coordinateTranslateAddIso, nativePagewiseIso,
    coordinateTranslatePageAddIso, coordinateTranslatePageMap,
    coordinateTranslateAssociatorIso, HomologicalComplex.restrictionMap,
    HomologicalComplex.Hom.isoOfComponents]
  simp only [eqToHom_trans]

/-- The native right unit agrees with the actual zero-translation chart. -/
theorem coordinateTranslateAddIso_zero_right
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (s : ℤ × ℤ) :
    (coordinateTranslateAddIso E s 0).hom ≫ eqToHom (by rw [add_zero]) =
      (coordinateTranslateZeroIso (coordinateTranslate E s)).hom := by
  apply SpectralSequence.hom_ext
  intro r hr
  ext p
  dsimp [coordinateTranslateAddIso, coordinateTranslateZeroIso, nativePagewiseIso,
    coordinateTranslatePageAddIso, coordinateTranslatePageZeroIso,
    HomologicalComplex.Hom.isoOfComponents, HomologicalComplex.restrictionXIso]
  simp

/-- The native left unit agrees with translation of the original zero-translation chart. -/
theorem coordinateTranslateAddIso_zero_left
    (E : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀) (t : ℤ × ℤ) :
    (coordinateTranslateAddIso E 0 t).hom ≫ eqToHom (by rw [zero_add]) =
      coordinateTranslateMap (coordinateTranslateZeroIso E).hom t := by
  apply SpectralSequence.hom_ext
  intro r hr
  ext p
  dsimp [coordinateTranslateAddIso, coordinateTranslateZeroIso, nativePagewiseIso,
    coordinateTranslatePageAddIso, coordinateTranslatePageZeroIso,
    coordinateTranslateMap, coordinateTranslatePageMap, HomologicalComplex.restrictionMap,
    HomologicalComplex.Hom.isoOfComponents, HomologicalComplex.restrictionXIso]
  simp

/-- Coordinate translation is an equivalence on actual native spectral sequences. -/
def coordinateTranslateEquivalence (w : ℤ → ℤ × ℤ) (r₀ : ℤ) (t : ℤ × ℤ) :
    SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀ ≌
      SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀ where
  functor := coordinateTranslateFunctor w r₀ t
  inverse := coordinateTranslateFunctor w r₀ (-t)
  unitIso :=
    (coordinateTranslateAddNatIso w r₀ t (-t) ≪≫
      eqToIso (by rw [add_neg_cancel]) ≪≫ coordinateTranslateZeroNatIso w r₀).symm
  counitIso :=
    coordinateTranslateAddNatIso w r₀ (-t) t ≪≫
      eqToIso (by rw [neg_add_cancel]) ≪≫ coordinateTranslateZeroNatIso w r₀
  functor_unitIso_comp E := by
    apply SpectralSequence.hom_ext
    intro r hr
    ext p
    dsimp [coordinateTranslateAddNatIso, coordinateTranslateZeroNatIso,
      coordinateTranslateAddIso, coordinateTranslateZeroIso, nativePagewiseIso,
      coordinateTranslatePageAddIso, coordinateTranslatePageZeroIso,
      coordinateTranslateMap, coordinateTranslateFunctor, coordinateTranslatePageMap,
      HomologicalComplex.restrictionMap, HomologicalComplex.Hom.isoOfComponents,
      HomologicalComplex.restrictionXIso]
    simp

/-- An actual native isomorphism remains an isomorphism under coordinate translation. -/
def coordinateTranslateIso
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (e : E ≅ F) (t : ℤ × ℤ) : coordinateTranslate E t ≅ coordinateTranslate F t :=
  (coordinateTranslateFunctor w r₀ t).mapIso e

@[simp]
theorem coordinateTranslateIso_hom
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (e : E ≅ F) (t : ℤ × ℤ) :
    (coordinateTranslateIso e t).hom = coordinateTranslateMap e.hom t := rfl

@[simp]
theorem coordinateTranslateIso_inv
    {E F : SpectralSequence C (fun r => ComplexShape.up' (w r)) r₀}
    (e : E ≅ F) (t : ℤ × ℤ) :
    (coordinateTranslateIso e t).inv = coordinateTranslateMap e.inv t := rfl

end CategoryTheory.SpectralSequence
