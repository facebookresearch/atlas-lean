/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FastPeriodicSwitching

/-!
# Tests for `Domains.Biology.Epidemiology.FastPeriodicSwitching`

The SIR fields are evaluated at the asymmetric state `(S, I, R) = (5, 3, 1)` with `α = 2`,
`σ = 2`, `N = 10`, so that confusing `S`, `I` and `R` changes every value. The reproduction
number is tested with distinct `β`, `σ`, `α`, the simplex against a violation of each of its four
conditions, and the lockdown policy `X = 2`, `Y = 5`, `βp = 1`, `βm = 1 / 4` at open and
lockdown days of two periods. A disease-free state is a solution and a state with infectives is
not; all theorems except `tendstoUniformlyOn_fpsp` are applied to these data.
-/

@[expose] public section

open MeasureTheory Set
open MathlibExt.Analysis.ODE.ControlAffineAveraging MathlibExt.Analysis.ODE.PWMPrimitiveBound
open Domains.Biology.Epidemiology.FastPeriodicSwitching

namespace DomainsTest.Biology.Epidemiology.FastPeriodicSwitching

/-! ### The SIR fields -/

-- `sirDrift 2 (5, 3, 1) = (0, -6, 6)`: recovery acts on `I = 3`.
example : sirDrift 2 !₂[5, 3, 1] = !₂[0, -6, 6] := by
  ext j; fin_cases j <;> simp [sirDrift] <;> norm_num

-- Recovery does not act on `S`: the value is not `(0, -10, 10)`.
example : sirDrift 2 !₂[5, 3, 1] ≠ !₂[0, -10, 10] := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [sirDrift] at this
  norm_num at this

-- `sirTransmission 2 10 (5, 3, 1) = (-3, 3, 0)`: `σ S I / N = 2 * 5 * 3 / 10`.
example : sirTransmission 2 10 !₂[5, 3, 1] = !₂[-3, 3, 0] := by
  ext j; fin_cases j <;> simp [sirTransmission] <;> norm_num

-- `R = 1` does not enter: `σ S R / N = 1` would give `(-1, 1, 0)`.
example : sirTransmission 2 10 !₂[5, 3, 1] ≠ !₂[-1, 1, 0] := by
  intro h
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [sirTransmission] at this
  norm_num at this

/-! ### `reproductionNumber` -/

-- `β σ / α = 3 * 2 / 4`.
example : reproductionNumber 3 2 4 = 3 / 2 := by
  norm_num [reproductionNumber]

-- The recovery rate divides: `β α / σ = 6` is wrong.
example : reproductionNumber 3 2 4 ≠ 6 := by
  norm_num [reproductionNumber]

/-! ### `sirSimplex` -/

example : !₂[5, 3, 2] ∈ sirSimplex 10 := by
  simp [sirSimplex]; norm_num

-- Total `9 ≠ 10`.
example : !₂[5, 3, 1] ∉ sirSimplex 10 := by
  simp [sirSimplex]; norm_num

-- Total `10`, but `S < 0`.
example : !₂[-1, 9, 2] ∉ sirSimplex 10 := by
  simp [sirSimplex]

-- Total `10`, but `I < 0`.
example : !₂[11, -3, 2] ∉ sirSimplex 10 := by
  simp [sirSimplex]

-- Total `10`, but `R < 0`.
example : !₂[6, 5, -1] ∉ sirSimplex 10 := by
  simp [sirSimplex]

/-! ### `fpspModulation` with `X = 2`, `Y = 5` -/

/-- Floor of `t / 7` on the period `[7 k, 7 (k + 1))`, used to evaluate the policy. -/
theorem floor_eq {t : ℝ} {k : ℤ} (h1 : (k : ℝ) * 7 ≤ t) (h2 : t < ((k : ℝ) + 1) * 7) :
    ⌊t / 7⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ (by norm_num)]; exact h1
  · rw [div_lt_iff₀ (by norm_num)]; exact h2

-- Day `1` is an open day of the first period.
example : fpspModulation 2 5 1 (1 / 4) 1 = 1 := by
  have h : ⌊(1 : ℝ) / 7⌋ = 0 := floor_eq (by norm_num) (by norm_num)
  simp only [fpspModulation, pwmSignal]
  norm_num [h]

-- Day `3` is a lockdown day of the first period.
example : fpspModulation 2 5 1 (1 / 4) 3 = 1 / 4 := by
  have h : ⌊(3 : ℝ) / 7⌋ = 0 := floor_eq (by norm_num) (by norm_num)
  simp only [fpspModulation, pwmSignal]
  norm_num [h]

-- The policy starts with the open days, not the lockdown days.
example : fpspModulation 2 5 1 (1 / 4) 3 ≠ 1 := by
  have h : ⌊(3 : ℝ) / 7⌋ = 0 := floor_eq (by norm_num) (by norm_num)
  simp only [fpspModulation, pwmSignal]
  norm_num [h]

-- Day `8` is an open day of the second period.
example : fpspModulation 2 5 1 (1 / 4) 8 = 1 := by
  have h : ⌊(8 : ℝ) / 7⌋ = 1 := floor_eq (by norm_num) (by norm_num)
  simp only [fpspModulation, pwmSignal]
  norm_num [h]

-- Day `13` is a lockdown day of the second period.
example : fpspModulation 2 5 1 (1 / 4) 13 = 1 / 4 := by
  have h : ⌊(13 : ℝ) / 7⌋ = 1 := floor_eq (by norm_num) (by norm_num)
  simp only [fpspModulation, pwmSignal]
  norm_num [h]

/-! ### Solutions of the switched SIR model -/

-- A disease-free state is a solution for any modulation.
example : IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10) (fun _ t => t)
    !₂[7, 0, 3] (fun _ => !₂[7, 0, 3]) := by
  refine ⟨continuousOn_const, fun t _ => ?_⟩
  have h : ∀ s, field (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10) (fun _ t => t) s
      !₂[7, 0, 3] = 0 := fun s => by
    ext j; fin_cases j <;> simp [field, sirDrift, sirTransmission]
  simp [h]

-- With one infective the state `(7, 1, 2)` is not stationary: at `t = 1` the `S` coordinate
-- would satisfy `7 = 7 - ∫₀¹ (1 / 2) * (2 * 7 * 1 / 10)`.
example : ¬ IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10) (fun _ _ => 1 / 2)
    !₂[7, 1, 2] (fun _ => !₂[7, 1, 2]) := by
  intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (h.integral_eq 1 zero_le_one)
  have hc : ∀ s, (field (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10) (fun _ _ => 1 / 2)
      s !₂[7, 1, 2]) = !₂[-(7 / 10), 7 / 10 - 2, 2] := fun s => by
    ext j; fin_cases j <;> simp [field, sirDrift, sirTransmission] <;> norm_num
  simp only [hc, intervalIntegral.integral_const, sub_zero, one_smul] at h1
  simp at h1

-- A constant Kermack–McKendrick solution without infectives gives a solution here.
example : IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10) (fun _ _ => 3)
    !₂[7, 0, 3] (fun _ => !₂[7, 0, 3]) := by
  have hS : MathlibExt.Biology.Epidemiology.SIR.IsSolution (3 * 2) 2 10 (fun _ => 7)
      (fun _ => 0) (fun _ => 3) :=
    ⟨fun t _ => by simpa using hasDerivAt_const t (7 : ℝ),
      fun t _ => by simpa using hasDerivAt_const t (0 : ℝ),
      fun t _ => by simpa using hasDerivAt_const t (3 : ℝ)⟩
  exact isSolution_of_sir hS

/-! ### The theorems on these data -/

-- The averaged modulation `2 / 7 + (5 / 7) (1 / 4) = 13 / 28` and reproduction number
-- `13 / 56` of the policy `X = 2`, `Y = 5` with `σ = 2`, `α = 4`.
example : periodMean (2 + 5) (fpspModulation 2 5 1 (1 / 4)) = 13 / 28 ∧
    reproductionNumber (periodMean (2 + 5) (fpspModulation 2 5 1 (1 / 4))) 2 4 = 13 / 56 := by
  obtain ⟨h1, h2⟩ := periodMean_fpspModulation (X := 2) (Y := 5) (βp := 1) (βm := 1 / 4)
    (σ := 2) (α := 4) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num [reproductionNumber]⟩

-- The simplex of a population of `10` is invariant for modulations in `[1 / 4, 1]`.
example : IsPositivelyInvariant (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10)
    (fun _ => 1 / 4) (fun _ => 1) (sirSimplex 10) :=
  isPositivelyInvariant_sirSimplex (by norm_num) (by norm_num) (by norm_num)

-- The averaging estimate holds for this SIR model.
example : ∃ α₁ α₂ α₃ : ℝ → ℝ, (StrictMonoOn α₁ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₁ t) ∧
    (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
    (StrictMonoOn α₃ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₃ t) ∧
    ∀ x₀ ∈ sirSimplex 10, ∀ y₀ ∈ sirSimplex 10, ∀ (T : Fin 1 → ℝ) (β : Fin 1 → ℝ → ℝ)
      (βstar : Fin 1 → ℝ), (∀ i, 0 < T i) → IsAdmissible (fun _ => 1 / 4) (fun _ => 1) β →
      (∀ i, Function.Periodic (β i) (T i)) → (∀ i, βstar i ∈ Icc (1 / 4) 1) →
      ∀ x y, IsSolution (sirDrift 2) (fun _ => sirTransmission 2 10) β x₀ x →
      IsSolution (sirDrift 2) (fun _ => sirTransmission 2 10) (fun i _ => βstar i) y₀ y →
      ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t,
      ‖x s - y s‖ ≤ α₁ t * ‖x₀ - y₀‖ + α₂ t * (⨆ i, T i) +
        α₃ t * ⨆ i, |periodMean (T i) (β i) - βstar i| :=
  exists_sir_averaging_bound (by norm_num) (by norm_num) (by norm_num) _ _

-- The concrete policy theorem exposes both the seven-day period and its mean `13 / 28`.
example :
    ∃ α₂ : ℝ → ℝ, (StrictMonoOn α₂ (Ici 0) ∧ ∀ t, 0 ≤ t → 0 ≤ α₂ t) ∧
      ∀ x y : ℝ → EuclideanSpace ℝ (Fin 3),
      IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10)
        (fun _ => fpspModulation 2 5 1 (1 / 4)) !₂[7, 0, 3] x →
      IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10)
        (fun _ _ => 13 / 28) !₂[7, 0, 3] y →
      ∀ t, 0 ≤ t → ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ α₂ t * 7 := by
  have hx₀ : !₂[(7 : ℝ), 0, 3] ∈ sirSimplex 10 := by
    norm_num [sirSimplex]
  obtain ⟨α₂, hα₂, hbound⟩ := exists_norm_sub_le_mul_period_fpsp
    (α := 2) (σ := 2) (N := 10) (βp := 1) (βm := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨α₂, hα₂, fun x y hx hy t ht s hs => ?_⟩
  have hy' : IsSolution (sirDrift 2) (fun _ : Fin 1 => sirTransmission 2 10)
      (fun _ _ => (2 : ℝ) / (2 + 5) * 1 + (1 - 2 / (2 + 5)) * (1 / 4)) !₂[7, 0, 3] y := by
    simpa only [show (2 : ℝ) / (2 + 5) * 1 + (1 - 2 / (2 + 5)) * (1 / 4) = 13 / 28 by
      norm_num] using hy
  have h := hbound 2 5 (by norm_num) (by norm_num) (by norm_num) !₂[7, 0, 3] hx₀ x y hx hy'
    t ht s hs
  norm_num at h ⊢
  exact h

end DomainsTest.Biology.Epidemiology.FastPeriodicSwitching
