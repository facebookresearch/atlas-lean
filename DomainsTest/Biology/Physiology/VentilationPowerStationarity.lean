/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.VentilationPowerStationarity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

/-!
# Stationarity of breathing power at fixed oxygen uptake: tests

Concrete instance with the identity amplitude `A(T) = T` on the period interval `(1, 2)`,
tracheal area `S₀ = 2`, resistance `R = 3` and compliance `C = 5`, evaluated at `T = 3/2`:
the elastic-plus-viscous split of the power, its derivative, the characterization of
critical periods as zeros of `G`, and the invariance under `R = 3, C = 5` versus
`R' = 15, C' = 1` (both with `R * C = 15`). As a corollary, `G` is strictly positive on
`(1, 2)` for this amplitude, so there is no critical period there. A second instance with
the decreasing amplitude `A(T) = 5 - T` on the period interval `(0, 2)`, tracheal area
`S₀ = 1`, resistance `R = 1` and compliance `C = 1/π²`, has `G(1) = 0`, so the theorem
gives a vanishing derivative of the power at `T = 1`: a critical period.
-/

namespace DomainsTest.Biology.VentilationPowerStationarity

open WantedExt.Biology.VentilationPowerStationarityWanted

/-- The identity amplitude is positive on `(1, 2)`. -/
private theorem id_pos : ∀ T ∈ Set.Ioo (1 : ℝ) 2, 0 < (fun t => t) T := by
  intro T hT
  obtain ⟨hlo, -⟩ := hT
  exact zero_lt_one.trans hlo

/-- The identity amplitude is differentiable on `(1, 2)`. -/
private theorem id_diff : DifferentiableOn ℝ (fun t : ℝ => t) (Set.Ioo 1 2) :=
  differentiable_id.differentiableOn

/-- `3/2` lies in the period interval `(1, 2)`. -/
private theorem mem_three_half : (3 / 2 : ℝ) ∈ Set.Ioo 1 2 := by
  norm_num [Set.mem_Ioo]

/-- Stationarity at the identity amplitude on `(1, 2)` with `S₀ = 2`, `R = 3`, `C = 5`,
evaluated at `T = 3/2`. -/
private theorem stat_at_three_half :
    (ventilationPower (3 / 2 : ℝ) (3 / 2) 2 3 5 =
      (3 / 2 : ℝ) ^ 2 * 2 ^ 2 * (3 / 2) / (2 * Real.pi ^ 2 * 5) +
        3 * (3 / 2 : ℝ) ^ 2 * 2 ^ 2 / 2) ∧
      HasDerivAt (fun t => ventilationPower t t 2 3 5)
        ((3 / 2 : ℝ) * 3 * 2 ^ 2 * stationarityFunction (fun t => t) 3 5 (3 / 2))
        (3 / 2) ∧
      (deriv (fun t => ventilationPower t t 2 3 5) (3 / 2) = 0 ↔
        stationarityFunction (fun t => t) 3 5 (3 / 2) = 0) ∧
      (∀ R' C' : ℝ, 0 < R' → 0 < C' → R' * C' = 3 * 5 →
        stationarityFunction (fun t => t) R' C' (3 / 2) =
          stationarityFunction (fun t => t) 3 5 (3 / 2) ∧
          (deriv (fun t => ventilationPower t t 2 R' C') (3 / 2) = 0 ↔
            deriv (fun t => ventilationPower t t 2 3 5) (3 / 2) = 0)) :=
  ventilationPower_stationarity (fun t : ℝ => t) 1 2 2 3 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    id_pos id_diff (3 / 2) mem_three_half

-- The power is the sum of elastic power and viscous power at the instance.
example : ventilationPower (3 / 2 : ℝ) (3 / 2) 2 3 5 =
    (3 / 2 : ℝ) ^ 2 * 2 ^ 2 * (3 / 2) / (2 * Real.pi ^ 2 * 5) +
      3 * (3 / 2 : ℝ) ^ 2 * 2 ^ 2 / 2 :=
  stat_at_three_half.1

-- The derivative along the identity amplitude at the instance.
example : HasDerivAt (fun t => ventilationPower t t 2 3 5)
    ((3 / 2 : ℝ) * 3 * 2 ^ 2 * stationarityFunction (fun t => t) 3 5 (3 / 2))
    (3 / 2) :=
  stat_at_three_half.2.1

-- Critical periods are exactly the zeros of `G` at the instance.
example : deriv (fun t => ventilationPower t t 2 3 5) (3 / 2) = 0 ↔
    stationarityFunction (fun t => t) 3 5 (3 / 2) = 0 :=
  stat_at_three_half.2.2.1

-- With `15 * 1 = 3 * 5`, the stationarity function is unchanged at the instance.
example : stationarityFunction (fun t : ℝ => t) 15 1 (3 / 2) =
    stationarityFunction (fun t : ℝ => t) 3 5 (3 / 2) :=
  (stat_at_three_half.2.2.2 15 1 (by norm_num) (by norm_num) (by norm_num)).1

-- With `15 * 1 = 3 * 5`, the critical periods agree at the instance.
example : deriv (fun t => ventilationPower t t 2 15 1) (3 / 2) = 0 ↔
    deriv (fun t => ventilationPower t t 2 3 5) (3 / 2) = 0 :=
  (stat_at_three_half.2.2.2 15 1 (by norm_num) (by norm_num) (by norm_num)).2

-- Corollary: with `A = id`, `G` is strictly positive on `(1, 2)`, so no period there
-- is critical.
example (T : ℝ) (hT : T ∈ Set.Ioo (1 : ℝ) 2) :
    deriv (fun t => ventilationPower t t 2 3 5) T ≠ 0 := by
  have hT_inst := ventilationPower_stationarity (fun t : ℝ => t) 1 2 2 3 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    id_pos id_diff T hT
  have hG : stationarityFunction (fun t : ℝ => t) 3 5 T ≠ 0 := by
    obtain ⟨hlo, -⟩ := hT
    have hTpos : 0 < T := zero_lt_one.trans hlo
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi2 : 0 < Real.pi ^ 2 := pow_pos hpi 2
    have d1 : 0 < Real.pi ^ 2 * 3 * 5 :=
      mul_pos (mul_pos hpi2 (by norm_num)) (by norm_num)
    have d2 : 0 < 2 * Real.pi ^ 2 * 3 * 5 :=
      mul_pos (mul_pos (mul_pos (by norm_num) hpi2) (by norm_num)) (by norm_num)
    have e1 : 0 < T / (Real.pi ^ 2 * 3 * 5) := div_pos hTpos d1
    have e2 : 0 < 1 + T / (Real.pi ^ 2 * 3 * 5) := add_pos zero_lt_one e1
    have e3 : 0 < T / (2 * Real.pi ^ 2 * 3 * 5) := div_pos hTpos d2
    have hderiv : deriv (fun t : ℝ => t) T = 1 := by rw [deriv_id'']
    unfold stationarityFunction
    rw [hderiv]
    change 1 * (1 + T / (Real.pi ^ 2 * 3 * 5)) + T / (2 * Real.pi ^ 2 * 3 * 5) ≠ 0
    exact ne_of_gt (add_pos (mul_pos zero_lt_one e2) e3)
  exact fun h => hG (hT_inst.2.2.1.mp h)

/-- The decreasing amplitude is positive on `(0, 2)`. -/
private theorem dec_pos : ∀ T ∈ Set.Ioo (0 : ℝ) 2, 0 < (fun t => 5 - t) T := by
  intro T hT
  obtain ⟨-, hhi⟩ := hT
  exact sub_pos.mpr (lt_trans hhi (by norm_num))

/-- The decreasing amplitude is differentiable on `(0, 2)`. -/
private theorem dec_diff : DifferentiableOn ℝ (fun t : ℝ => 5 - t) (Set.Ioo 0 2) := by
  have h5 : Differentiable ℝ (fun _ : ℝ => (5 : ℝ)) := differentiable_const 5
  have hid : Differentiable ℝ (fun t : ℝ => t) := differentiable_id
  have h : Differentiable ℝ (fun t : ℝ => 5 - t) := Differentiable.fun_sub h5 hid
  exact h.differentiableOn

/-- `1` lies in the period interval `(0, 2)`. -/
private theorem mem_one : (1 : ℝ) ∈ Set.Ioo 0 2 := by
  norm_num [Set.mem_Ioo]

/-- The derivative of the decreasing amplitude at `T = 1` is `-1`. -/
private theorem deriv_dec_at_one : deriv (fun t : ℝ => 5 - t) 1 = -1 := by
  have h5 : HasDerivAt (fun _ : ℝ => (5 : ℝ)) 0 1 := hasDerivAt_const 1 5
  have hid : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id' 1
  have h : HasDerivAt (fun t : ℝ => 5 - t) ((0 : ℝ) - 1) 1 :=
    HasDerivAt.fun_sub h5 hid
  rw [h.deriv]
  norm_num

/-- With `R = 1` and `C = 1/π²`, the stationarity function of the decreasing amplitude
vanishes at `T = 1`, since `π² R C = 1`. -/
private theorem G_dec_at_one :
    stationarityFunction (fun t : ℝ => 5 - t) 1 (1 / Real.pi ^ 2) 1 = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  have e1 : Real.pi ^ 2 * 1 * (1 / Real.pi ^ 2) = (1 : ℝ) := by field_simp
  have e2 : 2 * Real.pi ^ 2 * 1 * (1 / Real.pi ^ 2) = (2 : ℝ) := by field_simp
  unfold stationarityFunction
  rw [deriv_dec_at_one, e1, e2]
  norm_num

-- A zero of `G` gives a vanishing derivative: with `A t = 5 - t` on `(0, 2)`,
-- `S₀ = 1`, `R = 1`, `C = 1/π²`, the power is critical at `T = 1`.
example : deriv (fun t => ventilationPower (5 - t) t 1 1 (1 / Real.pi ^ 2)) 1 = 0 := by
  have hstat := ventilationPower_stationarity (fun t : ℝ => 5 - t) 0 2 1 1
    (1 / Real.pi ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (div_pos zero_lt_one (pow_pos Real.pi_pos 2)) dec_pos dec_diff 1 mem_one
  exact hstat.2.2.1.mpr G_dec_at_one

end DomainsTest.Biology.VentilationPowerStationarity
