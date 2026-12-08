/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorAmplitude
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialEventuallySplitDifference

/-!
# Earned top-degree conditions for sharp native holim amplitude

An epimorphic original difference on the actual top cohomology tower
makes its actual R1lim quotient zero. The generic sharp Milnor amplitude
criterion then applies to the original native holim.

Literal sections of top transition maps from a fixed stage onward, or
actual eventual top transition isomorphisms, earn that epimorphism through
the existing recursive difference APIs. These are conditions on original
maps; no ML, output isomorphism or chosen model is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialMilnorAmplitudeConditions

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

open SequentialMilnorAmplitude

theorem top_isZero_of_difference_epi {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    [Epi (sequentialDifference (sequentialHomologyTower K a))] : IsZero (topObstruction K a) := by
  have hπ : sequentialRightDerivedOneπ (sequentialHomologyTower K a) = 0 := by
    apply (cancel_epi (sequentialDifference (sequentialHomologyTower K a))).1
    rw [sequentialDifference_rightDerivedOneπ_zero, comp_zero]
  exact IsZero.of_epi_eq_zero _ hπ

theorem sharp_of_difference_epi {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) [Epi (sequentialDifference (sequentialHomologyTower K a))] : HolimLE K a :=
  sharp hK top_isZero_of_difference_epi

theorem top_isZero_of_eventual_sections {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (N : ℕ)
    (s : ∀ n : ℕ, N ≤ n → (K.obj (op n)).homology a ⟶ (K.obj (op (n + 1))).homology a)
    (hs : ∀ n : ℕ, ∀ hn : N ≤ n, s n hn ≫
      (sequentialHomologyTower K a).map (homOfLE (Nat.le_succ n)).op = 𝟙 _) :
    IsZero (topObstruction K a) := by
  haveI : Epi (sequentialDifference (sequentialHomologyTower K a)) :=
    (sequentialDifferenceSplitEpiOfEventuallySections (sequentialHomologyTower K a) N s hs).epi
  exact top_isZero_of_difference_epi

theorem sharp_of_eventual_sections {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) (N : ℕ)
    (s : ∀ n : ℕ, N ≤ n → (K.obj (op n)).homology a ⟶ (K.obj (op (n + 1))).homology a)
    (hs : ∀ n : ℕ, ∀ hn : N ≤ n, s n hn ≫
      (sequentialHomologyTower K a).map (homOfLE (Nat.le_succ n)).op = 𝟙 _) : HolimLE K a :=
  sharp hK (top_isZero_of_eventual_sections N s hs)

theorem sharp_of_eventual_top_isomorphisms {K : ℕᵒᵖ ⥤ CochainComplex C ℤ} {a : ℤ}
    (hK : StageLE K a) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → IsIso ((sequentialHomologyTower K a)
      .map (homOfLE (Nat.le_succ n)).op)) : HolimLE K a := by
  haveI : Epi (sequentialDifference (sequentialHomologyTower K a)) :=
    (sequentialDifferenceSplitEpiOfEventuallyTransitionIso (sequentialHomologyTower K a) N h).epi
  exact sharp_of_difference_epi hK

end CochainComplex.SequentialMilnorAmplitudeConditions
