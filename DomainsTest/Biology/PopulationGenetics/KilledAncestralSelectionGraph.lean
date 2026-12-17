/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.KilledAncestralSelectionGraph
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-! Tests for the killed ancestral selection graph and the mutation–selection equation:

* the equilibrium `ȳ` from its formula: `ȳ = 1 / 2` for `s = 1`, `u = 2`, `ν₀ = 3 / 8` (where the
  square root is `√4 = 2`) and for `s = 1`, `u = 1 / 2`, `ν₀ = 0`, and `ȳ = ν₁` for `s = 0`; the
  right-hand side vanishes there, computed from the definition;
* the propensities of the Moran model of size `10` and its mass-action field;
* an explicit law of the line count: for `s = 0` and `ν₀ = 1` nothing branches and nothing is
  pruned, and from `n` lines `P(R_t = n) = e^{-u n t}` (non-vacuity of `IsLineCountLaw`), together
  with existence for other parameters;
* the main theorem applied: the martingale identity, and for `s = 1`, `u = 1 / 2`, `ν₀ = 0` the
  probability `(1 / 2)^n` of absorption in `0`;
* non-vacuity of the Moran limit: the hypotheses of `tendsto_moran` hold for a genuine unit Poisson
  process (exponential interarrivals on an infinite product space) in the case `ν₀ = 0` started
  with every individual unfit, where no event can occur.
-/

open Set Real Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal

namespace DomainsTest.Biology.PopulationGenetics.KilledAncestralSelectionGraph

open Domains.Biology.PopulationGenetics.KilledAncestralSelectionGraph
open Domains.Biology.PopulationGenetics.MutationSelectionInteraction
open MathlibExt.Probability.KilledLinearBirthDeath
open MathlibExt.Biology.Dynamics.StochasticCRNLLN MathlibExt.Biology.Dynamics.ComplexBalanced

/-! ### The equilibrium -/

/-- `ȳ = (1 + 2 - √((1 - 2)² + 4 (3/8) 2)) / 2 = (3 - √4) / 2 = 1 / 2`. -/
example : equilibrium 1 2 (3 / 8) = 1 / 2 := by
  rw [equilibrium, ite_eq_right one_ne_zero]
  have : ((1 : ℝ) - 2 / 1) ^ 2 + 4 * (3 / 8) * (2 / 1) = 2 ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- The right-hand side vanishes at `1 / 2` for `s = 1`, `u = 2`, `ν₀ = 3 / 8`. -/
example : field 1 0 2 (3 / 8) (1 / 2) = 0 := by norm_num [field]

/-- For `ν₀ = 0` and `u < s`, `ȳ = u / s`: here `ȳ = 1 / 2`. -/
example : equilibrium 1 (1 / 2) 0 = 1 / 2 := by
  rw [equilibrium, ite_eq_right one_ne_zero]
  have : ((1 : ℝ) - 1 / 2 / 1) ^ 2 + 4 * 0 * (1 / 2 / 1) = (1 / 2) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Without selection, `ȳ = ν₁`. -/
example : equilibrium 0 1 (1 / 4) = 3 / 4 := by norm_num [equilibrium]

/-- `ȳ` is a zero of the right-hand side, from the general statement. -/
example : field 1 0 2 (3 / 8) (equilibrium 1 2 (3 / 8)) = 0 :=
  field_equilibrium zero_le_one two_pos ⟨by norm_num, by norm_num⟩

/-! ### The Moran model -/

/-- With `3` fit and `7` unfit individuals in a population of size `10`, for `s = 1 / 2`, `u = 1`
and `ν₀ = 1 / 4`: the four events occur at rates `21 / 10`, `63 / 20`, `9 / 4` and `7 / 4`. -/
example (h : ∀ r, 0 ≤ moranRate (1 / 2) 1 (1 / 4) r) :
    (moranModel h 10).propensity 0 ![3, 7] = 21 / 10 ∧
      (moranModel h 10).propensity 1 ![3, 7] = 63 / 20 ∧
      (moranModel h 10).propensity 2 ![3, 7] = 9 / 4 ∧
      (moranModel h 10).propensity 3 ![3, 7] = 7 / 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := moranModel_propensity h (N := 10) (by norm_num) ![3, 7]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

/-- The mass-action field of the Moran model at `(3 / 4, 1 / 4)` is `(-F(1 / 4), F(1 / 4))`. -/
example : moranNetwork.massActionField (moranRate (1 / 2) 1 (1 / 4)) ![1 - 1 / 4, 1 / 4] 1 =
    field (1 / 2) 0 1 (1 / 4) (1 / 4) := by
  rw [massActionField_moran]
  rfl

/-! ### Laws of the line count -/

/-- With `s = 0` and `ν₀ = 1` the process stays at `n` lines until it is killed at rate `u n`. -/
noncomputable def killedOnly (u : ℝ) (n : ℕ) (t : ℝ) (m : ℕ) : ℝ :=
  if m = n then exp (-(u * n * t)) else 0

/-- **An explicit law of the line count** (non-vacuity of `IsLineCountLaw`): for `s = 0`,
`u ≥ 0` and `ν₀ = 1`, `P(R_t = n) = e^{-u n t}` from `n` lines. -/
theorem isLineCountLaw_killedOnly {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    IsLineCountLaw 0 u 1 n (killedOnly u n) := by
  unfold IsLineCountLaw
  rw [sub_self, mul_zero, mul_one]
  refine ⟨fun m ↦ by simp [killedOnly], fun t _ m ↦ ?_, fun t ht m ↦ ?_, fun m ↦ ?_, fun t _ m ↦ ?_⟩
  · unfold killedOnly
    split_ifs <;> positivity
  · unfold killedOnly
    split_ifs
    · exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    · exact zero_le_one
  · unfold killedOnly
    split_ifs
    · exact (continuous_exp.comp (by fun_prop)).continuousOn
    · exact continuousOn_const
  · have hd : HasDerivAt (fun τ ↦ exp (-(u * n * τ))) (exp (-(u * n * t)) * -(u * n)) t := by
      have h1 : HasDerivAt (fun τ ↦ -(u * n * τ)) (-(u * n)) t := by
        have := (hasDerivAt_id t).const_mul (-(u * n))
        convert this using 1
        · funext x
          simp
        · simp
      exact h1.exp
    rcases m with _ | m
    · rcases n with _ | n
      · simpa [killedOnly, forwardRHS] using hasDerivAt_const t (1 : ℝ)
      · simpa [killedOnly, forwardRHS] using hasDerivAt_const t (0 : ℝ)
    · by_cases hm : m + 1 = n
      · subst hm
        simp only [killedOnly, forwardRHS, ite_true]
        convert hd using 1
        push_cast
        simp
        ring
      · simp only [killedOnly, forwardRHS, hm, ite_false]
        convert hasDerivAt_const t (0 : ℝ) using 1
        simp

/-- Laws exist for other parameters too, here `s = 1`, `u = 1 / 2`, `ν₀ = 1 / 3` and `5` lines. -/
example : ∃ p, IsLineCountLaw 1 (1 / 2) (1 / 3) 5 p :=
  exists_isForwardSolution (by norm_num) (by norm_num) (by norm_num) 5

/-! ### The main theorem applied -/

/-- **The martingale identity** for `s = 1`, `u = 2`, `ν₀ = 3 / 8`, where `ȳ = 1 / 2`:
`E[ȳ^{R_r} | R_0 = n] = ȳ^n` for every law from `n` lines. -/
example {n : ℕ} {p : ℝ → ℕ → ℝ} (hp : IsLineCountLaw 1 2 (3 / 8) n p) {r : ℝ} (hr : 0 ≤ r) :
    HasSum (fun m ↦ p r m * equilibrium 1 2 (3 / 8) ^ m) (equilibrium 1 2 (3 / 8) ^ n) :=
  (duality_and_absorption.{0} zero_le_one two_pos ⟨by norm_num, by norm_num⟩).2.2.2.2.2.2.2.2.2.1
    n p hp r hr

/-- **Absorption below the error threshold**: for `s = 1`, `u = 1 / 2` and `ν₀ = 0`, the line
count from `n ≥ 1` lines is absorbed in `0` with probability `(1 / 2)^n < 1`, and the rest of its
mass leaves every finite set. -/
example {n : ℕ} (hn : 1 ≤ n) {p : ℝ → ℕ → ℝ} (hp : IsLineCountLaw 1 (1 / 2) 0 n p) :
    Tendsto (fun r ↦ p r 0) atTop (𝓝 ((1 / 2 : ℝ) ^ n)) ∧
      ∀ K, Tendsto (fun r ↦ ∑ m ∈ Finset.range K, p r (m + 1)) atTop (𝓝 0) := by
  have hmain := duality_and_absorption.{0} (s := 1) (u := 1 / 2) (ν₀ := 0) zero_le_one
    (by norm_num) ⟨le_rfl, zero_le_one⟩
  obtain ⟨-, -, -, h, -, hK⟩ :=
    hmain.2.2.2.2.2.2.2.2.2.2.2 n p hp hn |>.2.2.1 rfl (by norm_num)
  exact ⟨by simpa using h, hK⟩

/-! ### Non-vacuity of the Moran limit -/

/-- The coordinates of the infinite product of rate-`1` exponential laws. -/
theorem expCoord_hasLaw (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ => ω i) (expMeasure ((1 : ℝ≥0) : ℝ))
      (Measure.infinitePi fun _ : ℕ => expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨(measurable_pi_apply i).aemeasurable, by
    simpa using Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i⟩

/-- The coordinate counting process is a unit-rate Poisson process. -/
theorem isPoissonProcess_expCount :
    IsPoissonProcess (PoissonProcess.count fun (i : ℕ) (ω : ℕ → ℝ) => ω i) 1
      (Measure.infinitePi fun _ : ℕ => expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  exact PoissonProcess.isPoissonProcess_count (by norm_num) expCoord_hasLaw
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) fun _ => measurable_id)

/-- In the Moran model with `ν₀ = 0`, the population of `N` unfit individuals is a chain path for
every counting path that starts at `0`: no event can occur. -/
theorem isChainPath_allUnfit (h : ∀ r, 0 ≤ moranRate 1 1 0 r) (N : ℕ) {y : Fin 4 → ℝ≥0 → ℕ}
    (hy : ∀ r, y r 0 = 0) :
    IsChainPath (moranModel h N) y (fun _ ↦ ![0, N]) where
  measurable_coord _ := measurable_const
  intervalIntegrable_propensity r t := by
    have : (moranModel h N).propensity r ![0, N] = 0 := by
      simp only [moranModel, massAction, massActionPropensity_eq_prod, Fin.prod_univ_two]
      fin_cases r <;> simp [moranNetwork, moranRate]
    simp only [this]
    exact intervalIntegrable_const
  coord_eq t _ i := by
    have hp : ∀ r, (moranModel h N).propensity r ![0, N] = 0 := by
      intro r
      simp only [moranModel, massAction, massActionPropensity_eq_prod, Fin.prod_univ_two]
      fin_cases r <;> simp [moranNetwork, moranRate]
    have hc : ∀ r, clock (moranModel h N) r (fun _ ↦ ![0, N]) t = 0 := by
      intro r
      simp [clock, hp]
    simp [hc, hy]

/-- **The hypotheses of `tendsto_moran` are satisfiable**: for `s = u = 1` and `ν₀ = 0`, driven by
the coordinate Poisson process and started with all `N` individuals unfit, the Moran chains follow
the constant solution `y ≡ 1` of the mutation–selection equation. -/
example (T ε : ℝ) (hε : 0 < ε) :
    haveI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
    Tendsto (fun N : ℕ ↦ Measure.infinitePi (fun _ : ℕ => expMeasure 1)
      {ω | ∃ t ∈ Icc 0 T, ε ≤ |((![0, N] : Fin 2 → ℕ) 1 : ℝ) / N - 1|}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hY := isPoissonProcess_expCount
  have hsol : IsSolution 1 0 1 0 (fun _ ↦ 1) := fun t _ ↦ by
    have hF : field 1 0 1 0 1 = 0 := by norm_num [field]
    simpa [hF] using hasDerivWithinAt_const t (Ici 0) (1 : ℝ)
  refine tendsto_moran (s := 1) (u := 1) (ν₀ := 0) zero_le_one zero_le_one ⟨le_rfl, zero_le_one⟩
    (Y := fun _ _ ↦ PoissonProcess.count fun (i : ℕ) (ω : ℕ → ℝ) => ω i)
    (X := fun N _ _ ↦ ![0, N]) (y := fun _ ↦ 1) (fun _ _ ↦ hY) (fun N ↦ ?_) hsol
    (fun δ hδ ↦ ?_) T hε
  · filter_upwards [hY.ae_zero] with ω h0
    exact isChainPath_allUnfit _ N fun _ ↦ h0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have : {ω : ℕ → ℝ | δ ≤ |((![0, N] : Fin 2 → ℕ) 0 : ℝ) / N - (1 - 1)| +
        |((![0, N] : Fin 2 → ℕ) 1 : ℝ) / N - 1|} = ∅ := by
      ext ω
      simp [div_self hN', not_le.2 hδ]
    rw [this, measure_empty]

end DomainsTest.Biology.PopulationGenetics.KilledAncestralSelectionGraph
