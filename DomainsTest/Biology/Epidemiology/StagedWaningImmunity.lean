/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StagedWaningImmunity

/-!
# Tests for `Domains.Biology.Epidemiology.StagedWaningImmunity`

Direct evaluations of every definition of the staged-waning-immunity model on a three-stage
example (`β = (3, 5, 7)`, `p = (0, 1/4, 1/2)`, `δ = 3`, `ω = 2`, `r = 2`, `μ = 1/2`), with a
second recovery rate `r = 1` that separates `r` from `ω`, checked against values computed by hand
from Elgart's system (2.1), together with negative examples for the predicates. A two-stage
example tests both sides of the slow-waning threshold, with and without boosting.
-/

@[expose] public section

open Domains.Biology.Epidemiology.StagedWaningImmunity

namespace DomainsTest.Biology.Epidemiology.StagedWaningImmunity

/-- **Three-stage test parameters.** `β i = 2 i + 3`, `p i = i / 4`, `δ = 3`, `ω = 2`, `r = 2`
and `μ = 1/2`, so that `β = (3, 5, 7)` and `p = (0, 1/4, 1/2)` on the stages `0, 1, 2`.

Source: test values chosen here for the model of S. Elgart, arXiv:2109.05605v2 (2021), system
(2.1). -/
noncomputable def P₁ : Params where
  β i := 2 * (i : ℝ) + 3
  p i := (i : ℝ) / 4
  δ := 3
  ω := 2
  r := 2
  μ := 1 / 2

/-- **Test state.** The state with prevalence `1/10` and stages `(1/5, 3/10, 2/5)`.

Source: test values chosen here. -/
noncomputable def xT : Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 1 / 10) ![1 / 5, 3 / 10, 2 / 5]

/-- **Test disease-free state.** The state with prevalence `0` and stages
`(26/129, 8/43, 79/129)`, computed by hand from Eqs. (3.5)–(3.6) for `P₁`.

Source: test values chosen here. -/
noncomputable def E₁ : Unit ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 0) ![26 / 129, 8 / 43, 79 / 129]

/-! ### Rates and the transfer matrix -/

example : boost P₁ 0 = 0 ∧ boost P₁ 1 = 1 / 2 ∧ boost P₁ 2 = 1 := by
  norm_num [boost, P₁]

example : wane P₁ 0 = 3 ∧ wane P₁ 1 = 9 / 4 ∧ wane P₁ 2 = 3 / 2 := by
  norm_num [wane, P₁]

-- The last stage does not wane: its outflow rate is `boost P₁ 2 + μ = 3 / 2`, not `3`.
example : outRate 2 P₁ 0 = 7 / 2 ∧ outRate 2 P₁ 1 = 13 / 4 ∧ outRate 2 P₁ 2 = 3 / 2 := by
  norm_num [outRate, boost, wane, P₁]

example : suscMatrix 2 P₁ 0 0 = -7 / 2 ∧ suscMatrix 2 P₁ 0 1 = 1 / 2 ∧ suscMatrix 2 P₁ 0 2 = 1 ∧
    suscMatrix 2 P₁ 1 0 = 3 ∧ suscMatrix 2 P₁ 1 1 = -13 / 4 ∧ suscMatrix 2 P₁ 1 2 = 0 ∧
    suscMatrix 2 P₁ 2 0 = 0 ∧ suscMatrix 2 P₁ 2 1 = 9 / 4 ∧ suscMatrix 2 P₁ 2 2 = -3 / 2 := by
  norm_num [suscMatrix, outRate, boost, wane, P₁]

/-! ### The vector field -/

example : field 2 P₁ xT (.inl ()) = 6 / 25 := by
  norm_num [field, xT, P₁, Fin.sum_univ_succ, Fin.sum_univ_zero]

example : field 2 P₁ xT (.inr 0) = -1 / 100 := by
  norm_num [field, xT, P₁, suscMatrix, outRate, boost, wane, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

example : field 2 P₁ xT (.inr 1) = -21 / 40 := by
  norm_num [field, xT, P₁, suscMatrix, outRate, boost, wane, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

example : field 2 P₁ xT (.inr 2) = 59 / 200 := by
  norm_num [field, xT, P₁, suscMatrix, outRate, boost, wane, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

-- The recovery rate `r` and the booster rate `ω` play different roles: with `r = 1` (and still
-- `ω = 2`) the prevalence and `S_0` components change.
example : field 2 { P₁ with r := 1 } xT (.inl ()) = 17 / 50 := by
  norm_num [field, xT, P₁, Fin.sum_univ_succ, Fin.sum_univ_zero]

example : field 2 { P₁ with r := 1 } xT (.inr 0) = -11 / 100 := by
  norm_num [field, xT, P₁, suscMatrix, outRate, boost, wane, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ, Fin.sum_univ_zero]

private theorem field_E₁ : field 2 P₁ E₁ = 0 := by
  funext k
  rcases k with u | i
  · norm_num [field, E₁]
  · fin_cases i <;>
      norm_num [field, E₁, P₁, suscMatrix, outRate, boost, wane, Matrix.mulVec, dotProduct,
        Fin.sum_univ_succ, Fin.sum_univ_zero]

/-! ### Admissibility, solutions and feasibility -/

example : Admissible 2 P₁ where
  μ_pos := by norm_num [P₁]
  r_nonneg := by norm_num [P₁]
  δ_nonneg := by norm_num [P₁]
  ω_nonneg := by norm_num [P₁]
  p_nonneg i _ := by simp only [P₁]; positivity
  p_le_one i hi := by
    simp only [P₁]
    have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    linarith
  p_zero := by norm_num [P₁]
  β_nonneg i _ := by simp only [P₁]; positivity

-- Boosting the most-immune stage (`p 0 = 1 / 4`) is not admissible.
example : ¬ Admissible 2 { P₁ with p := fun i => ((i : ℝ) + 1) / 4 } := fun h => by
  have := h.p_zero
  norm_num at this

-- A model without deaths is not admissible.
example : ¬ Admissible 2 { P₁ with μ := 0 } := fun h => by
  have := h.μ_pos
  norm_num at this

-- Each sign and range condition is needed: one parameter at a time leaves its range.
example : ¬ Admissible 2 { P₁ with r := -1 } := fun h => by
  have := h.r_nonneg
  norm_num at this

example : ¬ Admissible 2 { P₁ with δ := -1 } := fun h => by
  have := h.δ_nonneg
  norm_num at this

example : ¬ Admissible 2 { P₁ with ω := -1 } := fun h => by
  have := h.ω_nonneg
  norm_num at this

example : ¬ Admissible 2 { P₁ with p := fun i => -(i : ℝ) } := fun h => by
  have := h.p_nonneg 1 (by norm_num)
  norm_num at this

example : ¬ Admissible 2 { P₁ with p := fun i => 2 * (i : ℝ) } := fun h => by
  have := h.p_le_one 2 le_rfl
  norm_num at this

example : ¬ Admissible 2 { P₁ with β := fun i => (i : ℝ) - 1 } := fun h => by
  have := h.β_nonneg 0 (by norm_num)
  norm_num at this

example : IsSolution 2 P₁ (fun _ => E₁) := fun t _ => by
  rw [field_E₁]
  exact hasDerivAt_const t E₁

-- A constant curve at a state where the field does not vanish is not a solution.
example : ¬ IsSolution 2 P₁ (fun _ => xT) := fun h => by
  have h0 := (h 0 le_rfl).unique (hasDerivAt_const 0 xT)
  have := congrFun h0 (.inl ())
  norm_num [field, xT, P₁, Fin.sum_univ_succ, Fin.sum_univ_zero] at this

-- A solution needs its derivative at `t = 0` too: this curve jumps from `xT` to the
-- equilibrium `E₁` and is constant for `t > 0`.
example : ¬ IsSolution 2 P₁ (fun t => if t ≤ 0 then xT else E₁) := fun h => by
  have hc := ((h 0 le_rfl).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he : (fun t : ℝ => if t ≤ 0 then xT else E₁) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun _ => E₁ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [not_le.2 (Set.mem_Ioi.1 ht)]
  have h2 := tendsto_nhds_unique (hc.congr' he) tendsto_const_nhds
  have := congrFun h2 (.inl ())
  norm_num [xT, E₁] at this

example : IsFeasible 2 E₁ := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases k with u | i
    · norm_num [E₁]
    · fin_cases i <;> norm_num [E₁]
  · norm_num [E₁, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]

-- Components adding up to `1` are not enough: one of them is negative here.
example : ¬ IsFeasible 2 (Sum.elim (fun _ => 1 / 2) ![-1 / 2, 1 / 2, 1 / 2]) := fun h => by
  have := h.1 (.inr 0)
  norm_num at this

-- Nonnegative components are not enough: they add up to `3 / 2` here.
example : ¬ IsFeasible 2 (Sum.elim (fun _ => 0) ![1 / 2, 1 / 2, 1 / 2]) := fun h => by
  have := h.2
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero] at this

-- The prevalence counts in the normalization: the stages of `xT` add up to `9 / 10`, and its
-- prevalence `1 / 10` brings the total to `1`.
example : IsFeasible 2 xT := by
  refine ⟨fun k => ?_, ?_⟩
  · rcases k with u | i
    · norm_num [xT]
    · fin_cases i <;> norm_num [xT]
  · norm_num [xT, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero]

-- Stages adding up to `1` are not enough once the prevalence is positive.
example : ¬ IsFeasible 2 (Sum.elim (fun _ => 1 / 10) ![0, 0, 1]) := fun h => by
  have := h.2
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero] at this

-- Nonnegative components adding up to less than `1` are not feasible either.
example : ¬ IsFeasible 2 (Sum.elim (fun _ => 0) ![0, 0, 1 / 2]) := fun h => by
  have := h.2
  norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_zero] at this

-- The prevalence must be nonnegative too: here only `I` is negative, and the total is `1`.
example : ¬ IsFeasible 2 (Sum.elim (fun _ => -1 / 10) ![1 / 10, 1 / 2, 1 / 2]) := fun h => by
  have := h.1 (.inl ())
  norm_num at this

/-! ### The disease-free state and the reproduction number -/

example : stageRatio 2 P₁ 0 = 1 ∧ stageRatio 2 P₁ 1 = 12 / 13 ∧ stageRatio 2 P₁ 2 = 18 / 13 := by
  norm_num [stageRatio, outRate, boost, wane, P₁, Finset.prod_range_succ]

example : dfeFirst 2 P₁ = 26 / 129 := by
  norm_num [dfeFirst, stageRatio, outRate, boost, wane, P₁, Finset.prod_range_succ,
    Finset.sum_range_succ]

example : dfeStage 2 P₁ 0 = 26 / 129 ∧ dfeStage 2 P₁ 1 = 8 / 43 ∧
    dfeStage 2 P₁ 2 = 79 / 129 := by
  norm_num [dfeStage, dfeFirst, stageRatio, outRate, boost, wane, P₁, Finset.prod_range_succ,
    Finset.sum_range_succ]

example : dfe 2 P₁ = E₁ := by
  funext k
  rcases k with u | i
  · rfl
  · fin_cases i <;>
      norm_num [dfe, E₁, dfeStage, dfeFirst, stageRatio, outRate, boost, wane, P₁,
        Finset.prod_range_succ, Finset.sum_range_succ]

example : R0 2 P₁ = 1502 / 645 := by
  norm_num [R0, dfeStage, dfeFirst, stageRatio, outRate, boost, wane, P₁,
    Finset.prod_range_succ, Finset.sum_range_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]

/-! ### Scheme B and the prevalence equation -/

example : (schemeB 2 P₁ 5).p 0 = 0 ∧ (schemeB 2 P₁ 5).p 1 = 0 ∧ (schemeB 2 P₁ 5).p 2 = 1 ∧
    (schemeB 2 P₁ 5).ω = 5 ∧ (schemeB 2 P₁ 5).δ = 3 ∧ (schemeB 2 P₁ 5).β 1 = 5 := by
  norm_num [schemeB, P₁]

-- Boosting the least-immune stage at rate `3` lowers `R₀` from `β 2 / (r + μ) = 14 / 5`.
example : R0 2 (schemeB 2 P₁ 3) = 1298 / 635 := by
  norm_num [R0, schemeB, dfeStage, dfeFirst, stageRatio, outRate, boost, wane, P₁,
    Finset.prod_range_succ, Finset.sum_range_succ, Fin.sum_univ_succ, Fin.sum_univ_zero]

example : prevalenceEquation 2 P₁ 2 0 = -13 / 5 ∧ prevalenceEquation 2 P₁ 2 1 = 87 / 133 ∧
    prevalenceEquation 2 P₁ 2 (1 / 2) = 1 / 3 ∧ prevalenceEquation 2 P₁ 0 0 = -9 := by
  norm_num [prevalenceEquation, P₁]

end DomainsTest.Biology.Epidemiology.StagedWaningImmunity

end

namespace DomainsTest.Biology.Epidemiology.StagedWaningImmunity

open Domains.Biology.Epidemiology.StagedWaningImmunity
open WantedExt.Biology.Epidemiology.StagedWaningImmunityWanted

-- Two susceptible stages with (β₀, β₁) = (0, 2), no recovery or boosting, and μ = 1.
private noncomputable def twoStage : Params :=
  ⟨fun i => 2 * i, fun _ => 0, 0, 0, 0, 1⟩

private theorem twoStage_admissible : Admissible 1 twoStage where
  μ_pos := zero_lt_one
  r_nonneg := le_rfl
  δ_nonneg := le_rfl
  ω_nonneg := le_rfl
  p_nonneg _ _ := le_rfl
  p_le_one _ _ := zero_le_one
  p_zero := rfl
  β_nonneg i _ := mul_nonneg (by norm_num) (Nat.cast_nonneg i)

private theorem twoStage_mono {i j : ℕ} (h : i ≤ j) : twoStage.β i ≤ twoStage.β j :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num)

-- Boosting the last stage at rate 2 puts the same population below threshold: 2 < 3.
example : ∃ d₀ > 0, ∀ d : ℝ, 0 ≤ d → d ≤ d₀ → ∀ y, IsFeasible 1 y → 0 < y (.inl ()) →
    field 1 { schemeB 1 twoStage 2 with δ := d } y ≠ 0 := by
  have hP : Admissible 1 (schemeB 1 twoStage 2) :=
    { twoStage_admissible with
      ω_nonneg := by norm_num [schemeB]
      p_nonneg := fun i _ => by by_cases h : i = 1 <;> simp [schemeB, h]
      p_le_one := fun i _ => by by_cases h : i = 1 <;> simp [schemeB, h]
      p_zero := by norm_num [schemeB] }
  obtain ⟨d₀, hd₀, _, h⟩ := endemic_equilibrium_of_slow_waning hP (by decide)
    (fun _ _ hij _ => twoStage_mono hij) (by norm_num [schemeB, twoStage])
  exact ⟨d₀, hd₀, fun d hd hdd => (h d hd hdd).1 (by norm_num [twoStage, schemeB, boost])⟩

-- Without boosting the threshold reverses, and at zero waning the endemic prevalence is 1/2.
example : ∃! y, IsFeasible 1 y ∧ field 1 twoStage y = 0 ∧ y (.inl ()) = 1 / 2 := by
  obtain ⟨d₀, hd₀, K, h⟩ := endemic_equilibrium_of_slow_waning twoStage_admissible (by decide)
    (fun _ _ hij _ => twoStage_mono hij) (by norm_num [twoStage])
  obtain ⟨E, hf, _, he, hu, hloc, _⟩ := (h 0 le_rfl hd₀.le).2 (by norm_num [twoStage, boost])
  have hhalf := hloc (1 / 2) (by constructor <;> norm_num)
    (by norm_num [prevalenceEquation, twoStage, boost])
  simp only [Real.sqrt_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at hhalf
  refine ⟨E, ⟨hf, he, hhalf⟩, ?_⟩
  rintro y ⟨hy, hyf, hyi⟩
  exact hu y hy (by rw [hyi]; norm_num) hyf

end DomainsTest.Biology.Epidemiology.StagedWaningImmunity
