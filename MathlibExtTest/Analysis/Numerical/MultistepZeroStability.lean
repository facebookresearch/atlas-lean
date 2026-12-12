/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.MultistepZeroStability
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Boundary tests for zero-stability on the computed part of a multistep trace. -/

namespace MathlibExt.Analysis.Numerical.LinearMultistep

open LinearMultistepData

-- A field may depend on the state: explicit Euler for y' = y is zero-stable even though
-- perturbations can grow across a fixed positive interval.
example : IsZeroStable (k := 1) (by decide) ![-1, 1] ![1, 0] (by norm_num [Fin.last])
    (Or.inl (by norm_num)) (fun _ y ↦ y) 0 1 :=
  explicitEuler_isZeroStable zero_le_one continuous_snd.continuousOn
    (L := 1) (fun _ _ ↦ LipschitzWith.id)

private theorem secondDifference_last : (![1, -2, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by
  norm_num [Fin.last]

private theorem secondDifference_first : (![1, -2, 1] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

private noncomputable def secondDifference : LinearMultistepData 2 :=
  linearMultistepMethod 2 (by decide) ![1, -2, 1] ![0, 0, 0]
    secondDifference_last (Or.inl secondDifference_first)

-- Constant zero and n ↦ n both have zero second difference on every mesh.
private theorem affineTrace (h : ℝ) (hh : 0 < h) (s : ℝ) :
    secondDifference.IsTrace (fun _ _ ↦ 0) 0 1 h ![0, s] (fun n ↦ n * s) := by
  rw [secondDifference, isTrace_iff]
  refine ⟨zero_le_one, hh, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro n _
    simp [Fin.last, Fin.sum_univ_two, Nat.cast_add]
    ring

-- A double unit root is not harmless: two starts with discrepancy at most one produce
-- discrepancy n, with the observed node still inside [0,1] on arbitrarily fine meshes.
example : ¬ IsZeroStable (k := 2) (by decide) ![1, -2, 1] ![0, 0, 0]
    (by norm_num [Fin.last]) (Or.inl (by norm_num)) (fun _ _ ↦ 0) 0 1 := by
  rintro ⟨_, _, _, K, h₀, _, hh₀, _, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (K : ℝ)
  have hp : 0 < (n : ℝ) := K.coe_nonneg.trans_lt hn
  let h := min h₀ (1 / (n : ℝ))
  have hh : 0 < h := lt_min hh₀ (one_div_pos.mpr hp)
  have ht : 0 + n * h ≤ (1 : ℝ) := by
    rw [zero_add, mul_comm, ← le_div_iff₀ hp]
    exact min_le_right ..
  have initial : ‖(![0, 1] : Fin 2 → ℝ) - ![0, 0]‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    fin_cases i <;> norm_num [Real.norm_eq_abs]
  have hbound := hb h ⟨hh, min_le_left ..⟩ _ _ _ _ (affineTrace h hh 1) (affineTrace h hh 0) n ht
  have hle := hbound.trans (mul_le_mul_of_nonneg_left initial K.coe_nonneg)
  exact (not_le_of_gt hn) (by simpa [abs_of_pos hp] using hle)

-- At equality in the implicit-step restriction, backward Euler for y' = y on [0,1]
-- with h = 1 and initial value 0 has arbitrary value at the right endpoint.
example (v : ℝ) :
    (linearMultistepMethod 1 (by decide) ![-1, 1] ![0, 1]
      (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace
        (fun _ y ↦ y) 0 1 1 ![0] (fun n ↦ if n = 0 then 0 else v) := by
  apply isTrace_iff.mpr
  refine ⟨zero_le_one, zero_lt_one, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · intro n hn
    have hs : ((n + 1 : ℕ) : ℝ) ≤ 1 := by simpa using hn
    have hn' : n + 1 ≤ 1 := by exact_mod_cast hs
    obtain rfl : n = 0 := by omega
    norm_num [Fin.last, Fin.sum_univ_one]

-- The left endpoint is included even when no update fits. The values at n = 1 below differ,
-- but cannot be compared on [0,0] with a positive step.
example (v : ℝ) : (linearMultistepMethod 1 (by decide) ![-1, 1] ![1, 0]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))).IsTrace
      (fun _ y ↦ y) 0 0 1 ![0] (fun n ↦ if n = 0 then 0 else v) := by
  apply isTrace_iff.mpr
  refine ⟨le_rfl, zero_lt_one, ?_, ?_⟩
  · intro i
    fin_cases i
    norm_num
  · intro n hn
    have hbad : (n : ℝ) + 1 ≤ 0 := by simpa using hn
    linarith [Nat.cast_nonneg (α := ℝ) n]

end MathlibExt.Analysis.Numerical.LinearMultistep
