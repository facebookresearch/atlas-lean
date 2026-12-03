/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ReinfectionCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Tests of the discrete hardcore Poisson model of reinfections: the infection count on concrete
exposure patterns, Cherednik's term `P(r, N, β)`, the weights for `N = 4` and `L = 1` by brute
force at `β = 1/2` and from `infectionCount_distribution` for every `β`, the positivity range and
why it needs `0 < β < 1`, the derivative form, and the continuous limit for `L_N = N`, `L_N = 0`
and `L_N = 2 ⌊N / 5⌋`. -/

open Domains.Biology.Epidemiology.ReinfectionCounts
open Filter Topology ProbabilityTheory Finset

namespace DomainsTest.Biology.Epidemiology.ReinfectionCounts

/-! ### The infection count -/

/-- Started with one day of immunity left and `L = 2`, exposures on days `1, 2, 3` give one
infection, on day `2`. -/
example : infectionsFrom 2 1 [true, true, true] = 1 := by decide

/-- Started with no immunity, the same exposures give infections on days `1` and `4` of
`[true, true, true, true]`. -/
example : infectionsFrom 2 0 [true, true, true, true] = 2 := by decide

/-- With `L = 1`, exposures on days `1, 2, 3, 4` give infections on days `1` and `3`. -/
example : infections 1 (fun _ : Fin 4 => true) = 2 := by decide

/-- With `L = 2`, they give infections on days `1` and `4`. -/
example : infections 2 (fun _ : Fin 4 => true) = 2 := by decide

/-- Without immunity every exposure is an infection. -/
example : infections 0 (fun _ : Fin 4 => true) = 4 := by decide

/-- Exposures on days `2` and `3` with `L = 1`: day `3` is immune, so one infection. -/
example : infections 1 ![false, true, true, false] = 1 := by decide

/-- An exposure right after the immunity window is an infection again. -/
example : infections 1 ![true, false, true, false] = 2 := by decide

/-- With `N = 4` and `L = 1`, `1`, `7`, `8` and `0` patterns have `0`, `1`, `2` and `3`
infections. -/
example :
    (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 0).card = 1 ∧
      (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 1).card = 7 ∧
      (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 2).card = 8 ∧
      (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 3).card = 0 := by
  decide

/-! ### The weights at `β = 1/2`, by brute force -/

-- At `β = 1/2` every pattern has weight `(1/2)^N`, so the weight of `r` infections is a count.
theorem infectionWeight_half (N L r : ℕ) :
    infectionWeight N L (1 / 2) r =
      (univ.filter fun ω : Fin N → Bool => infections L ω = r).card * (1 / 2 : ℝ) ^ N := by
  have hw : ∀ ω : StatMech.ConfigSpace (Fin N),
      StatMech.configWeight (1 / 2) ω = (1 / 2 : ℝ) ^ N := by
    intro ω
    unfold StatMech.configWeight StatMech.edgeWeight
    rw [show (fun e => if ω e = true then (1 / 2 : ℝ) else 1 - 1 / 2) = fun _ => 1 / 2 by
      funext e
      split_ifs <;> norm_num]
    simp
  unfold infectionWeight StatMech.prob
  simp only [hw, Set.indicator_apply, Set.mem_ofPred_eq, ← sum_mul, sum_boole]

/-- With `N = 4`, `L = 1` and `β = 1/2`, the weights of `0`, `1`, `2` and `3` infections are
`1/16`, `7/16`, `1/2` and `0`. -/
example :
    infectionWeight 4 1 (1 / 2) 0 = 1 / 16 ∧ infectionWeight 4 1 (1 / 2) 1 = 7 / 16 ∧
      infectionWeight 4 1 (1 / 2) 2 = 1 / 2 ∧ infectionWeight 4 1 (1 / 2) 3 = 0 := by
  have c0 : (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 0).card = 1 := by decide
  have c1 : (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 1).card = 7 := by decide
  have c2 : (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 2).card = 8 := by decide
  have c3 : (univ.filter fun ω : Fin 4 → Bool => infections 1 ω = 3).card = 0 := by decide
  simp only [infectionWeight_half, c0, c1, c2, c3]
  norm_num

/-! ### Cherednik's term `P(r, N, β)` -/

/-- `P(2, 4, β) = C(2, 2) β^2 (1 - β)^0` for `L = 1`. -/
example (β : ℝ) : hardcoreTerm 1 β 2 4 = β ^ 2 := by
  norm_num [hardcoreTerm]

/-- `P(1, 3, β) = C(2, 1) β (1 - β)` for `L = 1`. -/
example (β : ℝ) : hardcoreTerm 1 β 1 3 = 2 * β * (1 - β) := by
  norm_num [hardcoreTerm]

/-- `P(3, 4, β) = 0` for `L = 1`, as `4 < (1 + 1) · 3`. -/
example (β : ℝ) : hardcoreTerm 1 β 3 4 = 0 := by
  norm_num [hardcoreTerm]

/-- `P(r, N, β) = 0` for `r < 0`, and for `N < 0 ≤ r`. -/
example (β : ℝ) : hardcoreTerm 1 β (-1) 4 = 0 ∧ hardcoreTerm 1 β 0 (-1) = 0 := by
  norm_num [hardcoreTerm]

/-! ### The distribution for `N = 4` and `L = 1` -/

/-- The finite-`N` formula gives `π_2 = β^2 + β · 2 β (1 - β) = 3 β^2 - 2 β^3` for every
`0 ≤ β ≤ 1`; at `β = 1/2` this is the brute-force value `1/2`. -/
example (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : infectionWeight 4 1 β 2 = 3 * β ^ 2 - 2 * β ^ 3 := by
  rw [infectionCount_distribution.2.1 4 1 β h0 h1 2]
  norm_num [hardcoreTerm]
  ring

/-- The derivative form for `r = 1`: `F_1(X) = X^3 (1 - X) / (1 - X)`, so
`π_1 = 3 β (1 - β)^2 + β (1 - β)^3` for `0 < β ≤ 1`; at `β = 1/2` this is `7/16`. -/
example (β : ℝ) (h0 : 0 < β) (h1 : β ≤ 1) :
    infectionWeight 4 1 β 1 = 3 * β * (1 - β) ^ 2 + β * (1 - β) ^ 3 := by
  rw [infectionCount_distribution.2.2.1 4 1 β h0.le h1 1 one_pos (by norm_num)]
  have hX : (1 : ℝ) - (1 - β) ≠ 0 := by
    rw [sub_sub_cancel]
    exact h0.ne'
  simp only [Nat.sub_self, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, mul_one]
  rw [div_self hX]
  norm_num

/-- Positivity for `N = 4`, `L = 1` and `0 < β < 1`: `π_2 > 0`, as `2 ≤ 5/2`, and `π_3 = 0`. -/
example (β : ℝ) (h0 : 0 < β) (h1 : β < 1) :
    0 < infectionWeight 4 1 β 2 ∧ infectionWeight 4 1 β 3 = 0 := by
  have hpos := infectionCount_distribution.2.2.2.1 4 1 β h0 h1
  refine ⟨(hpos 2).2 (by norm_num), ?_⟩
  have hnot : ¬ 0 < infectionWeight 4 1 β 3 := fun h => by
    have := (hpos 3).1 h
    norm_num at this
  have hnn : 0 ≤ infectionWeight 4 1 β 3 := by
    have h := infectionCount_distribution.1 4 1 β.toNNReal (Real.toNNReal_le_one.mpr h1.le) 3
    rw [Real.coe_toNNReal β h0.le] at h
    rw [h]
    exact MeasureTheory.measureReal_nonneg
  linarith [not_lt.mp hnot]

/-- Why item 4 needs `0 < β < 1`: for `N = 2` and `L = 1`, both `r = 0` and `r = 1` satisfy
`r ≤ (N + L) / (L + 1) = 3/2`, yet `π_1 = 0` at `β = 0` and `π_0 = 0` at `β = 1`. -/
example : infectionWeight 2 1 0 1 = 0 ∧ infectionWeight 2 1 1 0 = 0 := by
  constructor
  · rw [infectionCount_distribution.2.1 2 1 0 le_rfl zero_le_one 1]
    norm_num [hardcoreTerm]
  · rw [infectionCount_distribution.2.2.2.2.2.1 2 1 1 zero_le_one le_rfl]
    norm_num

/-- `π_0 = (1 - β)^4` whatever the immunity interval. -/
example (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (L : ℕ) : infectionWeight 4 L β 0 = (1 - β) ^ 4 :=
  infectionCount_distribution.2.2.2.2.2.1 4 L β h0 h1

/-- The weights sum to `1`. -/
example (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : HasSum (infectionWeight 4 1 β) 1 :=
  infectionCount_distribution.2.2.2.2.1 4 1 β h0 h1

/-! ### The continuous limit -/

-- `L_N = N` has `L_N / N → 1`.
theorem tendsto_id_div : Tendsto (fun N : ℕ => ((N : ℕ) : ℝ) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  field_simp

/-- With `L_N = N` (`ν = 1`, so `r♭ = 1`): `π_1 → Π(0, 1) - Π(α, 0) = 1 - e^{-α}`, and
`π_r → 0` for `r ≥ 2`. -/
example (α : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ => infectionWeight N N (α / N) 1) atTop (𝓝 (1 - Real.exp (-α))) ∧
      Tendsto (fun N : ℕ => infectionWeight N N (α / N) 2) atTop (𝓝 0) := by
  have h := infectionCount_distribution.2.2.2.2.2.2 α 1 (fun N => N) hα zero_le_one le_rfl
    tendsto_id_div
  refine ⟨?_, h.2.2.2.1 one_pos 2 (by norm_num)⟩
  have h1 := h.2.1 one_pos 1 one_pos (by norm_num)
  norm_num [poissonCDF_zero_left, poissonCDF_zero_right] at h1
  exact h1

/-- With `L_N = 0` (`ν = 0`) the limit is the Poisson law of mean `α`. -/
example (α : ℝ) (hα : 0 < α) (r : ℕ) :
    Tendsto (fun N : ℕ => infectionWeight N 0 (α / N) r) atTop
      (𝓝 (Real.exp (-α) * α ^ r / r.factorial)) :=
  (infectionCount_distribution.2.2.2.2.2.2 α 0 (fun _ => 0) hα le_rfl zero_le_one
    (by simp)).2.2.2.2 rfl r

-- `L_N = 2 ⌊N / 5⌋` has `L_N / N → 2 / 5`.
theorem tendsto_two_mul_div_five :
    Tendsto (fun N : ℕ => ((2 * (N / 5) : ℕ) : ℝ) / N) atTop (𝓝 (2 / 5)) := by
  have hlow : Tendsto (fun N : ℕ => (2 / 5 : ℝ) - 8 / 5 / N) atTop (𝓝 (2 / 5)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (8 / 5 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h5 : (N : ℝ) ≤ 5 * ((N / 5 : ℕ) : ℝ) + 4 := by
      have := Nat.lt_div_mul_add (a := N) (b := 5) (by norm_num)
      exact_mod_cast (by omega : N ≤ 5 * (N / 5) + 4)
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN']
    push_cast
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have h5 : 5 * ((N / 5 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N 5
    rw [div_le_iff₀ hN']
    push_cast
    linarith

/-- With `L_N = 2 ⌊N / 5⌋` (`ν = 2/5`, so `r♭ = 2` and `1 / ν = 5/2 ∉ ℤ`): one more atom,
`π_3 → 1 - Π(α / 5, 2)`. -/
example (α : ℝ) (hα : 0 < α) :
    Tendsto (fun N : ℕ => infectionWeight N (2 * (N / 5)) (α / N) 3) atTop
      (𝓝 (1 - poissonCDF (α / 5) 2)) := by
  have h := infectionCount_distribution.2.2.2.2.2.2 α (2 / 5) (fun N => 2 * (N / 5)) hα
    (by norm_num) (by norm_num) tendsto_two_mul_div_five
  have hfloor : ⌊1 / (2 / 5 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hnot : 1 / (2 / 5 : ℝ) ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨m, hm⟩
    have h2 : ((2 * m : ℤ) : ℝ) = 5 := by
      push_cast
      rw [hm]
      norm_num
    have : 2 * m = 5 := by exact_mod_cast h2
    omega
  have h3 := h.2.2.1 (by norm_num) hnot
  rw [hfloor] at h3
  convert h3 using 4
  push_cast
  ring

end DomainsTest.Biology.Epidemiology.ReinfectionCounts
