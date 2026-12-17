/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magnetic energy of two coupled circuits

## i. Overview

The magnetic energy is a quadratic form in the two currents. Completing the square gives
criteria for positive definiteness and positive semidefiniteness, including singular cases.
The strict bound on mutual inductance is conditional on positive definiteness.

## ii. Key result

- `WantedExt.Physics.coupledInductors_energy`: both criteria, the completed square, and the
  normalized coupling bound, in the original namespace.

## iii. Table of contents

- A. The energy criterion

## iv. References

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
  [Chapter 17, §17-8](https://www.feynmanlectures.caltech.edu/II_17.html#Ch17-S8),
  Eqs. (17.38) and (17.40), gives the energy formula and its completed square.

## A. The energy criterion
-/

namespace WantedExt.Physics

open Real

/-- Let `L₁ L₂ M : ℝ` and `U I₁ I₂ = (1 / 2) * L₁ * I₁ ^ 2 + (1 / 2) * L₂ * I₂ ^ 2 + M * I₁ * I₂`,
the energy of two coupled circuits with self-inductances `L₁, L₂`, mutual inductance `M` and
currents `I₁, I₂`. Then:

1. `U I₁ I₂ > 0` for all `(I₁, I₂) ≠ (0, 0)` if and only if `L₁ > 0` and `L₁ * L₂ > M ^ 2`, and then
   also `L₂ > 0`;
2. for `L₁ ≠ 0`,
   `U I₁ I₂ = (1 / 2) * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + (1 / 2) * (L₂ - M ^ 2 / L₁) * I₂ ^ 2`;
3. in the case of item 1, `|M| < √(L₁ * L₂)`, and `M = k * √(L₁ * L₂)` with `-1 < k < 1`;
4. `U I₁ I₂ ≥ 0` for all currents if and only if `L₁ ≥ 0`, `L₂ ≥ 0` and `L₁ * L₂ ≥ M ^ 2`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Section 17-6, Eq. (17.30), and Section 17-8, Eqs. (17.37)–(17.43) and
(17.48). -/
public theorem coupledInductors_energy (L₁ L₂ M : ℝ) :
    let U : ℝ → ℝ → ℝ := fun I₁ I₂ => 1 / 2 * L₁ * I₁ ^ 2 + 1 / 2 * L₂ * I₂ ^ 2 + M * I₁ * I₂
    ((∀ I₁ I₂ : ℝ, (I₁, I₂) ≠ (0, 0) → 0 < U I₁ I₂) ↔ 0 < L₁ ∧ M ^ 2 < L₁ * L₂) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ → 0 < L₂) ∧
    (L₁ ≠ 0 → ∀ I₁ I₂ : ℝ,
      U I₁ I₂ = 1 / 2 * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + 1 / 2 * (L₂ - M ^ 2 / L₁) * I₂ ^ 2) ∧
    (0 < L₁ ∧ M ^ 2 < L₁ * L₂ →
      |M| < √(L₁ * L₂) ∧ ∃ k : ℝ, -1 < k ∧ k < 1 ∧ M = k * √(L₁ * L₂)) ∧
    ((∀ I₁ I₂ : ℝ, 0 ≤ U I₁ I₂) ↔ 0 ≤ L₁ ∧ 0 ≤ L₂ ∧ M ^ 2 ≤ L₁ * L₂) := by
  intro U
  have hSquare (h₁ : L₁ ≠ 0) (I₁ I₂ : ℝ) :
      U I₁ I₂ = 1 / 2 * L₁ * (I₁ + M / L₁ * I₂) ^ 2 + 1 / 2 * (L₂ - M ^ 2 / L₁) * I₂ ^ 2 := by
    dsimp [U]
    field_simp
    ring
  have hCoeff (h₁ : L₁ ≠ 0) : L₂ - M ^ 2 / L₁ = (L₁ * L₂ - M ^ 2) / L₁ := by
    field_simp
  have hAxis₁ : U 1 0 = L₁ / 2 := by
    dsimp [U]
    ring
  have hAxis₂ : U 0 1 = L₂ / 2 := by
    dsimp [U]
    ring
  -- These currents make the first square vanish.
  have hCancel (h₁ : L₁ ≠ 0) : U (-(M / L₁)) 1 = (L₁ * L₂ - M ^ 2) / (2 * L₁) := by
    rw [hSquare h₁, hCoeff h₁, ← div_div]
    ring
  refine ⟨?_, ?_, hSquare, ?_, ?_⟩
  · constructor
    · intro h
      have h₁ : 0 < L₁ := (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).1
        (hAxis₁ ▸ h 1 0 (by simp))
      refine ⟨h₁, ?_⟩
      have hU := h (-(M / L₁)) 1 (by simp)
      rwa [hCancel h₁.ne', lt_div_iff₀ (by positivity : 0 < 2 * L₁), zero_mul, sub_pos] at hU
    · rintro ⟨h₁, hdet⟩ I₁ I₂ hI
      have h₂ : 0 < L₂ - M ^ 2 / L₁ := by
        rw [hCoeff h₁.ne', lt_div_iff₀ h₁, zero_mul, sub_pos]
        exact hdet
      rw [hSquare h₁.ne']
      by_cases hI₂ : I₂ = 0
      · subst I₂
        have hI₁ : I₁ ≠ 0 := by
          simpa using hI
        simp only [mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact mul_pos (by positivity) (sq_pos_of_ne_zero hI₁)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sq_nonneg _))
          (mul_pos (by positivity) (sq_pos_of_ne_zero hI₂))
  · rintro ⟨h₁, hdet⟩
    exact pos_of_mul_pos_right ((sq_nonneg _).trans_lt hdet) h₁.le
  · rintro ⟨_, hdet⟩
    have hs : 0 < √(L₁ * L₂) := Real.sqrt_pos.2 ((sq_nonneg _).trans_lt hdet)
    have hM : |M| < √(L₁ * L₂) :=
      (Real.lt_sqrt (abs_nonneg _)).2 (by simpa only [sq_abs] using hdet)
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hM
    refine ⟨hM, M / √(L₁ * L₂), (lt_div_iff₀ hs).2 ?_, (div_lt_iff₀ hs).2 ?_,
      (div_mul_cancel₀ _ hs.ne').symm⟩
    · simpa only [neg_mul, one_mul] using hlo
    · simpa only [one_mul] using hhi
  · constructor
    · intro h
      have h₁ : 0 ≤ L₁ := by
        have hU := h 1 0
        rwa [hAxis₁, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul] at hU
      have h₂ : 0 ≤ L₂ := by
        have hU := h 0 1
        rwa [hAxis₂, le_div_iff₀ (by norm_num : (0 : ℝ) < 2), zero_mul] at hU
      refine ⟨h₁, h₂, ?_⟩
      rcases h₁.eq_or_lt with hzero | hpos
      · have hM : M = 0 := by
          by_contra hM
          -- A nonzero mutual term with zero first diagonal admits negative energy.
          have hneg : U (-(L₂ + 1) / (2 * M)) 1 = -(1 / 2) := by
            dsimp [U]
            rw [← hzero]
            field_simp
            ring
          have hU := h (-(L₂ + 1) / (2 * M)) 1
          rw [hneg] at hU
          norm_num at hU
        simp [← hzero, hM]
      · have hU := h (-(M / L₁)) 1
        rwa [hCancel hpos.ne', le_div_iff₀ (by positivity : 0 < 2 * L₁), zero_mul,
          sub_nonneg] at hU
    · rintro ⟨h₁, h₂, hdet⟩ I₁ I₂
      by_cases hzero : L₁ = 0
      · have hM : M = 0 := (sq_nonpos_iff M).mp (by simpa only [hzero, zero_mul] using hdet)
        simpa only [U, hzero, hM, mul_zero, zero_mul, zero_add, add_zero] using
          (show 0 ≤ (1 / 2 : ℝ) * L₂ * I₂ ^ 2 by positivity)
      · have hpos : 0 < L₁ := lt_of_le_of_ne h₁ (Ne.symm hzero)
        have hCoeffNonneg : 0 ≤ L₂ - M ^ 2 / L₁ := by
          rw [hCoeff hzero, le_div_iff₀ hpos, zero_mul, sub_nonneg]
          exact hdet
        rw [hSquare hzero]
        positivity

end WantedExt.Physics
