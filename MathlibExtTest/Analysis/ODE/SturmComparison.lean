/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import MathlibExt.Analysis.ODE.SturmComparison

/-!
# Tests for Sturm-type comparison for squared norms

The curve `J (s) = s` in `ℝ` (`w = s ^ 2`, `ψ = s`, `P = 1`) compared with `σ (s) = s` (`κ = 0`),
where both bounds are equalities; and the upper bound `sin t ^ 2 ≤ t ^ 2` on `(0, π)`, a case where
it is not attained, from `w = sin ^ 2`, `ψ = sin cos`, `σ (s) = s`.
-/

@[expose] public section

open Set

namespace MathlibExtTest.Analysis.ODE.SturmComparison

private theorem hasDerivAt_sq' (s : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * s) s := by
  simpa using hasDerivAt_pow 2 s

example (t : ℝ) (ht : t ∈ Ioo 0 1) : t ^ 2 * 1 ≤ t ^ 2 :=
  sq_mul_le_of_energy_inequality (w := fun s ↦ s ^ 2) (ψ := id) (P := fun _ ↦ 1)
    (E := fun _ ↦ 1) (σ := id) (τ := fun _ ↦ 1) (κ := 0) (b := 1)
    (fun s _ ↦ hasDerivAt_sq' s) (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ hasDerivAt_id s)
    (fun s _ ↦ by simpa using hasDerivAt_const s (1 : ℝ))
    (hasDerivAt_sq' 0).continuousAt.continuousWithinAt (hasDerivAt_id 0).hasDerivWithinAt
    (hasDerivAt_id 0).hasDerivWithinAt continuousWithinAt_const (by simp) rfl rfl rfl
    (fun s hs ↦ hs.1) (fun s hs ↦ by have := hs.1; positivity) (fun s _ ↦ by simp)
    (fun s _ ↦ by simp) t ht

example (t : ℝ) (ht : t ∈ Ioo 0 1) : t ^ 2 ≤ t ^ 2 * 1 :=
  le_sq_mul_of_mul_sub_mul_nonpos (w := fun s ↦ s ^ 2) (ψ := id) (P := fun _ ↦ 1) (σ := id)
    (τ := fun _ ↦ 1) (b := 1) (fun s _ ↦ hasDerivAt_sq' s) (fun s _ ↦ hasDerivAt_id s)
    (hasDerivAt_sq' 0).continuousAt.continuousWithinAt (hasDerivAt_id 0).hasDerivWithinAt
    (hasDerivAt_id 0).hasDerivWithinAt (by simp) rfl rfl rfl (fun s hs ↦ hs.1)
    (fun s _ ↦ by simp [sq]) t ht

-- The ratio `w / σ ^ 2` is monotone for this example.
example : MonotoneOn (fun s : ℝ ↦ s ^ 2 / id s ^ 2) (Ioo 0 1) :=
  monotoneOn_div_sq_of_energy_inequality (ψ := id) (P := fun _ ↦ 1) (E := fun _ ↦ 1)
    (τ := fun _ ↦ 1) (κ := 0) (fun s _ ↦ hasDerivAt_sq' s) (fun s _ ↦ hasDerivAt_id s)
    (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ by simpa using hasDerivAt_const s (1 : ℝ))
    (hasDerivAt_sq' 0).continuousAt.continuousWithinAt continuousWithinAt_const (by simp)
    (fun s hs ↦ hs.1) (fun s hs ↦ by have := hs.1; positivity) (fun s _ ↦ by simp)
    (fun s _ ↦ by simp)

-- A case where the upper bound is not attained: `sin t ^ 2 ≤ t ^ 2` on `(0, π)`.
example (t : ℝ) (ht : t ∈ Ioo 0 Real.pi) : Real.sin t ^ 2 ≤ t ^ 2 := by
  have hw : ∀ s, HasDerivAt (fun s ↦ Real.sin s ^ 2) (2 * (Real.sin s * Real.cos s)) s :=
    fun s ↦ by
      convert (Real.hasDerivAt_sin s).pow 2 using 1
      ring
  have hψ : HasDerivAt (fun s ↦ Real.sin s * Real.cos s)
      ((fun s ↦ Real.cos s ^ 2 - Real.sin s ^ 2) 0) 0 := by
    convert (Real.hasDerivAt_sin 0).mul (Real.hasDerivAt_cos 0) using 1
    simp
  have hA : ∀ s ∈ Ioo 0 Real.pi,
      id s * (Real.sin s * Real.cos s) - (fun _ ↦ (1 : ℝ)) s * Real.sin s ^ 2 ≤ 0 := by
    intro s hs
    have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have key : s * Real.cos s ≤ Real.sin s := by
      rcases lt_or_ge s (Real.pi / 2) with h | h
      · have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], h⟩
        have := Real.lt_tan hs.1 h
        rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos] at this
        exact this.le
      · have hcos : Real.cos s ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hs.2])
        nlinarith [hs.1]
    simp only [id]
    nlinarith
  have h := le_sq_mul_of_mul_sub_mul_nonpos (σ := id) (τ := fun _ ↦ 1)
    (P := fun s ↦ Real.cos s ^ 2 - Real.sin s ^ 2) (fun s _ ↦ hw s)
    (fun s _ ↦ hasDerivAt_id s) (hw 0).continuousAt.continuousWithinAt hψ.hasDerivWithinAt
    (hasDerivAt_id 0).hasDerivWithinAt (by simp) (by simp) rfl rfl (fun s hs ↦ hs.1) hA t ht
  simpa using h

end MathlibExtTest.Analysis.ODE.SturmComparison
