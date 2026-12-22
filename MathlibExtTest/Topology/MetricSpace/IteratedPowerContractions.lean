/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.IteratedPowerContractions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Sharp factors, eventual contraction before the unit radius, and the quarter-interval map -/

open Set Function Filter Topology Real
open scoped NNReal

namespace IteratedPowerContractionsTest

-- On [0,2/3] neither squaring itself nor its second iterate is a contraction. The third is.
example : IsLeast {n : ℕ | ∃ K : ℝ≥0, K < 1 ∧
    LipschitzOnWith K (fun x : ℝ ↦ x ^ 2)^[n] (Icc 0 (2 / 3))} 3 := by
  have he (n : ℕ) (K : ℝ≥0) := lipschitzOnWith_iterate_pow_iff (r := 2 / 3) (by norm_num)
    (m := 2) (by decide) n K
  constructor
  · refine ⟨1 / 2, by norm_num, ?_⟩
    apply (he 3 _).2
    apply NNReal.coe_le_coe.mp
    norm_num
  · rintro n ⟨K, hk, hl⟩
    have H := NNReal.coe_le_coe.mpr ((he n K).1 (by simpa using hl))
    have hk' : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hk
    by_contra! hn
    interval_cases n <;> norm_num at H <;> first | exact hk.not_ge H | linarith

-- The zero-th iterate is the identity even when a later iterate has a very small factor.
example (K : ℝ≥0) : LipschitzOnWith K (fun x : ℝ ↦ x ^ 3)^[0] (Icc 0 (1 / 4)) ↔ 1 ≤ K := by
  simpa using lipschitzOnWith_iterate_pow_iff (r := 1 / 4) (by norm_num) (m := 3) (by decide) 0 K

-- The same test distinguishes 3/4 from the unit-radius boundary without examining a single orbit.
example : Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) * (3 / 4 : ℝ) ^ (2 ^ n - 1)) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℝ) * (1 : ℝ) ^ (2 ^ n - 1)) atTop (𝓝 0) := by
  refine ⟨(tendsto_iterate_pow_factors_zero_iff (by norm_num) (by decide : 1 < 2)).2 (by norm_num),
    fun h ↦ ?_⟩
  exact lt_irrefl (1 : ℝ) ((tendsto_iterate_pow_factors_zero_iff zero_lt_one (by decide)).1 h)

-- Lebl I v6.3, Exercise 7.6.5, p. 300: use the actual interval self-map, not an unrestricted map.
example : let I := Icc (0 : ℝ) (1 / 4)
          ∃ F : I → I, (∀ x, (F x : ℝ) = (x : ℝ) ^ 2) ∧ ContractingWith (1 / 2) F ∧
            (∀ K : ℝ≥0, LipschitzWith K F → 1 / 2 ≤ K) ∧ ∀ x, IsFixedPt F x ↔ (x : ℝ) = 0 := by
  obtain ⟨hm, hk, hfix⟩ := quarter_interval_squaring
  let I := Icc (0 : ℝ) (1 / 4)
  let F (x : I) : I := ⟨(x : ℝ) ^ 2, hm x.2⟩
  refine ⟨F, fun _ ↦ rfl, ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩, ?_, ?_⟩
  · intro x y
    exact ((hk (1 / 2)).2 le_rfl).dist_le_mul x x.2 y y.2
  · intro K h
    apply (hk K).1
    exact lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ h.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  · intro x
    constructor
    · intro h
      have hmem : (x : ℝ) ∈ fixedPoints (fun t : ℝ ↦ t ^ 2) ∩ I := ⟨congrArg Subtype.val h, x.2⟩
      rw [hfix] at hmem
      exact hmem
    · intro hx
      apply Subtype.ext
      change (x : ℝ) ^ 2 = x
      rw [hx]; norm_num

end IteratedPowerContractionsTest
