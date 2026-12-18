/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear-reservoir catchment: explicit storage, ODE, and closed water budget

## i. Overview

A linear reservoir with constant inflow `I` and recession coefficient `k > 0`
obeys `S' = I - k * S`. Its storage is the explicit profile
`S(t) = I / k + (S0 - I / k) * exp (-k * t)`, and the integrated budget
`S(t) - S0 = I * t - k * ∫₀ᵗ S` closes exactly. Storage is a volume,
`I` a volume per time, and a depth flux would be converted by area; no
empirical validation is claimed.

## ii. Key results

- `EarthScience.storage_initial`: the profile starts at `S0`.
- `EarthScience.hasDerivAt_storage_solution`: the profile satisfies `S' = I - k * S`.
- `EarthScience.integrated_water_budget`: the time integral of storage in closed
  form, and the storage change equals inflow minus `k` times that integral.

## iii. Table of contents

- A. Explicit profile and its derivative
- B. Integrated water budget

## iv. References

- `HasDerivAt.exp` and `HasDerivAt.const_mul` / `const_add` in Mathlib
  (derivative of the exponential profile).
- `intervalIntegral.integral_eq_sub_of_hasDerivAt` in Mathlib (FTC for the
  integrated budget).
-/

@[expose] public section

namespace EarthScience

/-! ## A. Explicit profile and its derivative -/

/-- Storage of a linear reservoir with constant inflow `I`, recession coefficient `k`,
and initial storage `S0`. The physical decay regime has `0 < k`. With the convention
`x / 0 = 0`, the storage is constantly `S0` when `k = 0`. -/
noncomputable def linearReservoirStorage (I k S0 t : ℝ) : ℝ :=
  I / k + (S0 - I / k) * Real.exp (-k * t)

/-- For all real `I`, `k` and `S0`, storage at time `0` is the initial storage `S0`. This includes
`k = 0`, where the convention `x / 0 = 0` makes the storage constantly `S0`. -/
theorem storage_initial (I k S0 : ℝ) :
    linearReservoirStorage I k S0 0 = S0 := by
  simp only [linearReservoirStorage, mul_zero, Real.exp_zero, mul_one]
  ring

/-- For `k > 0`, the explicit profile `S(t) = I/k + (S0 - I/k) * exp (-k t)` satisfies
the linear-reservoir ODE `S' = I - k * S` at every time `t`. -/
theorem hasDerivAt_storage_solution {I k S0 : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (linearReservoirStorage I k S0)
      (I - k * linearReservoirStorage I k S0 t) t := by
  unfold linearReservoirStorage
  have hk' : k ≠ 0 := ne_of_gt hk
  have hlin : HasDerivAt (fun t : ℝ => -k * t) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-k * t))
      (Real.exp (-k * t) * (-k)) t := hlin.exp
  have hmul : HasDerivAt (fun t : ℝ => (S0 - I / k) * Real.exp (-k * t))
      ((S0 - I / k) * (Real.exp (-k * t) * (-k))) t :=
    hexp.const_mul (S0 - I / k)
  have hfull : HasDerivAt (fun t : ℝ => I / k + (S0 - I / k) * Real.exp (-k * t))
      ((S0 - I / k) * (Real.exp (-k * t) * (-k))) t :=
    hmul.const_add (I / k)
  have heq : (S0 - I / k) * (Real.exp (-k * t) * (-k))
      = I - k * (I / k + (S0 - I / k) * Real.exp (-k * t)) := by
    field_simp
    ring
  rw [heq] at hfull
  exact hfull

/-! ## B. Integrated water budget -/

/-- Integrated water budget for `k > 0`: the time integral of storage has the closed
form below, and the storage change closes the budget
`S(t) - S0 = I * t - k * ∫₀ᵗ S`. For `t < 0` the integral is oriented. -/
theorem integrated_water_budget {I k S0 : ℝ} (hk : 0 < k) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, linearReservoirStorage I k S0 u)
        = I * t / k + (S0 - I / k) * (1 - Real.exp (-k * t)) / k ∧
      linearReservoirStorage I k S0 t - S0
        = I * t - k * (∫ u in (0 : ℝ)..t, linearReservoirStorage I k S0 u) := by
  have hk' : k ≠ 0 := ne_of_gt hk
  have hcont : Continuous (linearReservoirStorage I k S0) := by
    unfold linearReservoirStorage
    fun_prop
  -- FTC applied to the ODE `S' = I - k * S`.
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_storage_solution hk x)
    ((continuous_const.sub (continuous_const.mul hcont)).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hcont.intervalIntegrable 0 t).const_mul k),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, storage_initial] at hFTC
  refine ⟨?_, by linarith⟩
  have hk_int : k * (∫ u in (0 : ℝ)..t, linearReservoirStorage I k S0 u)
      = I * t - (linearReservoirStorage I k S0 t - S0) := by
    linarith
  calc (∫ u in (0 : ℝ)..t, linearReservoirStorage I k S0 u)
      = (k * ∫ u in (0 : ℝ)..t, linearReservoirStorage I k S0 u) / k := by field_simp
    _ = I * t / k + (S0 - I / k) * (1 - Real.exp (-k * t)) / k := by
      rw [hk_int, linearReservoirStorage]
      field_simp
      ring

end EarthScience
