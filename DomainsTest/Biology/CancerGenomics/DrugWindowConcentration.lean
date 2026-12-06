/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowConcentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Tests for the drug concentration under a time-varying supply, the therapeutic window and the
window penalties: the Duhamel closed form against a constant infusion, a profile that is not a
solution, the role of each hypothesis of the window theorems, and penalty values and derivatives
at sample points.
-/

@[expose] public section

open Real Set MeasureTheory
open Domains.Biology.CancerGenomics.DrugWindowConcentration
open MathlibExt.Analysis.ODE.Caratheodory (IsSolution)

namespace DomainsTest.Biology.CancerGenomics.DrugWindowConcentration

/-! ### The pharmacokinetic equation -/

/-- A constant supply `u ≡ 1` with `M₀ = 1` gives `s(1) = 1 - e^{-1}`. -/
example : drugConcentration 1 (fun _ => 1) 1 = 1 - exp (-1) := by
  rw [drugConcentration_const one_ne_zero]
  norm_num

/-- The Duhamel integral is the Carathéodory solution of `s' + 2 s = 3`, `s(0) = 0` on `[0, 1]`. -/
example : IsSolution ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 1
    (fun _ => 3) 0 (drugConcentration 2 fun _ => 3) :=
  isSolution_drugConcentration zero_le_one (integrableOn_const (by simp))

/-- Ignoring elimination is detected: `s(t) = 3 t` solves `s' = 3` but is not a solution of
`s' + 2 s = 3`, since uniqueness would force `3 = (3 / 2) (1 - e^{-2})`. -/
example : ¬ IsSolution ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) 0 1
    (fun _ => 3) 0 (fun t => 3 * t) := by
  intro h
  have h1 := eqOn_drugConcentration zero_le_one (integrableOn_const (by simp)) h
    (right_mem_Icc.2 zero_le_one)
  rw [drugConcentration_const two_ne_zero] at h1
  norm_num at h1
  have := exp_pos (-2)
  linarith

/-- The classical equation `s' + M₀ s = u` at a continuity point: for `u ≡ 1`, `M₀ = 1`. -/
example (t : ℝ) :
    HasDerivAt (drugConcentration 1 fun _ => 1) (1 - 1 * drugConcentration 1 (fun _ => 1) t) t :=
  hasDerivAt_drugConcentration (fun _ _ => intervalIntegrable_const) continuousAt_const

/-- A nonnegative supply gives a nonnegative concentration. -/
example (t : ℝ) (ht : 0 ≤ t) : 0 ≤ drugConcentration 3 (fun τ => τ ^ 2) t :=
  drugConcentration_nonneg ht (ae_of_all _ sq_nonneg)

/-- The sign hypothesis matters: the supply `u ≡ -1` gives a negative concentration. -/
example : drugConcentration 1 (fun _ => -1) 1 < 0 := by
  rw [drugConcentration_const one_ne_zero]
  norm_num

/-- The bound `|s(t)| ≤ √t (∫₀ᵗ u²)^{1/2}` at `t = 1` for `u ≡ 1`, `M₀ = 1`. -/
example : |drugConcentration 1 (fun _ => 1) 1| ≤ √1 * √(∫ _ in (0 : ℝ)..1, (1 : ℝ) ^ 2) :=
  abs_drugConcentration_le_sqrt zero_le_one zero_le_one intervalIntegrable_const
    intervalIntegrable_const

/-! ### The therapeutic window -/

/-- The loading infusion reaches the floor exactly at the loading time. -/
example : drugConcentration 1 (fun _ => loadingRate 1 1 (2 / 5)) 1 = 2 / 5 := by
  rw [drugConcentration_loadingRate one_pos one_pos, div_self, mul_one]
  have : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
  linarith

/-- Condition (6) holds for `M₀ = 1`, `t₀ = 1`, `T = 2`, `s₋ = 2/5`, `s₊ = 4/5`:
`(1 - e^{-2}) / (1 - e^{-1}) = 1 + e^{-1} ≤ 2`. -/
theorem compatible_example :
    (1 - exp (-1 * 2)) / (1 - exp (-1 * 1)) * (2 / 5) ≤ 4 / 5 := by
  have he : exp (-1 * 2) = exp (-1 * 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
  have h1 : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h0 := exp_pos (-1 * 1)
  rw [he]
  generalize exp (-1 * 1) = e at h1 h0 ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (1 - e)]

/-- Under condition (6) the loading infusion keeps the concentration in the window. -/
example : InWindow (4 / 5) (2 / 5) 1 2 (drugConcentration 1 fun _ => loadingRate 1 1 (2 / 5)) :=
  inWindow_loadingRate one_pos one_pos (by norm_num) compatible_example

/-- The floor is enforced: the zero supply violates it on `(1, 2)`. -/
example : ¬ InWindow (4 / 5) (2 / 5) 1 2 (drugConcentration 1 0) := by
  rintro ⟨-, hfloor⟩
  have := hfloor (3 / 2) ⟨by norm_num, by norm_num⟩
  simp [drugConcentration_eq_integral] at this
  linarith

/-- The ceiling is enforced: the infusion `u ≡ 3` with `M₀ = 1` exceeds `s₊ = 4/5` at `t = 1`. -/
example : ¬ InWindow (4 / 5) 0 0 2 (drugConcentration 1 fun _ => 3) := by
  rintro ⟨hceil, -⟩
  have h := hceil 1 ⟨by norm_num, by norm_num⟩
  rw [drugConcentration_const one_ne_zero] at h
  norm_num at h
  have := exp_neg_one_lt_d9
  norm_num at this
  linarith

/-- The inverted window `s₋ = 2 > s₊ = 1` with `t₀ = T / 2` admits no profile. -/
example (s : ℝ → ℝ) : ¬ InWindow 1 2 1 2 s :=
  not_inWindow_of_lt zero_le_one one_lt_two one_lt_two s

/-! ### Penalties -/

example : ceilingPenalty 1 3 = 4 ∧ ceilingPenalty 1 (1 / 2) = 0 := by
  norm_num [ceilingPenalty]

example : floorPenalty 2 1 = 1 ∧ floorPenalty 2 3 = 0 := by
  norm_num [floorPenalty]

/-- `f₁'(3) = 4` for `s₊ = 1`, and `f₂'(1) = -2` for `s₋ = 2`. -/
example : HasDerivAt (ceilingPenalty 1) 4 3 ∧ HasDerivAt (floorPenalty 2) (-2) 1 := by
  refine ⟨(hasDerivAt_ceilingPenalty 1 3).congr_deriv (by norm_num),
    (hasDerivAt_floorPenalty 2 1).congr_deriv (by norm_num)⟩

/-- The floor term of the penalty gradient switches on at `t₀`. -/
example : penaltyGradient 1 2 5 1 4 = 0 ∧ penaltyGradient 1 2 5 1 6 = -2 ∧
    penaltyGradient 1 2 5 3 6 = 4 := by
  norm_num [penaltyGradient]

/-- The zero supply pays the floor penalty `∫_{(1, 2)} (2/5)² = 4/25`. -/
example : windowPenalty (4 / 5) (2 / 5) 1 2 (drugConcentration 1 0) = 4 / 25 := by
  simp only [windowPenalty, drugConcentration_eq_integral, Pi.zero_apply, mul_zero,
    intervalIntegral.integral_zero]
  simp only [ceilingPenalty, floorPenalty, setIntegral_const, Real.volume_real_Ioo_of_le
    (by norm_num : (0 : ℝ) ≤ 2), Real.volume_real_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-- The loading concentration pays no penalty. -/
example : windowPenalty (4 / 5) (2 / 5) 1 2
    (drugConcentration 1 fun _ => loadingRate 1 1 (2 / 5)) = 0 :=
  windowPenalty_eq_zero_of_inWindow
    (inWindow_loadingRate one_pos one_pos (by norm_num) compatible_example)

/-- A vanishing penalty of a continuous profile certifies the window. -/
example {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 2))
    (h : windowPenalty (4 / 5) (2 / 5) 1 2 s = 0) : s (3 / 2) ≤ 4 / 5 ∧ 2 / 5 ≤ s (3 / 2) :=
  have hw := (windowPenalty_eq_zero_iff zero_le_one hs).1 h
  ⟨hw.1 _ ⟨by norm_num, by norm_num⟩, hw.2 _ ⟨by norm_num, by norm_num⟩⟩

end DomainsTest.Biology.CancerGenomics.DrugWindowConcentration
