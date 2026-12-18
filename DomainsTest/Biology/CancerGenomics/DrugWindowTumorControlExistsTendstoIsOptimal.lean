/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.DrugWindowTumorControlExistsTendstoIsOptimal

/-!
Tests for the penalty approximation of the drug-window-constrained optimal control: every
conclusion of `exists_tendsto_isOptimal` is exercised on an explicit instance on the unit ball of
`ℝ¹` whose penalized problems are all solved by the zero triple, and the theorem is applied to a
nondegenerate instance with nonzero initial density and an active efficacy floor to obtain a
solution of Problem (P) and the convergence of the total doses.
-/

open Real Set Filter Topology MeasureTheory Metric
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl
  WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

namespace DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsTendstoIsOptimal

/-- A window problem on the unit ball of `ℝ¹`: diffusion `k ≡ 1`, net growth rate
`d(s) = 1/5 - s`, elimination rate `M₀ = 1`, `λ = 1`, ceiling `s₊ = 4/5`, floor `s₋ = 2/5`, initial
density `y₀`, horizon `T` and loading time `t₀`. -/
noncomputable def ballProblem (y₀ : EuclideanSpace ℝ (Fin 1) → ℝ) (T t₀ : ℝ) : Problem 1 where
  Ω := ball 0 1
  k := fun _ => 1
  d := fun s => 1 / 5 - s
  sThreshold := 1 / 5
  M₀ := 1
  y₀ := y₀
  T := T
  controlCost := 1
  sPlus := 4 / 5
  sMinus := 2 / 5
  t₀ := t₀

instance : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

theorem ballProblem_hypotheses {y₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hy₀ : MemLp y₀ 2 (volume.restrict (ball 0 1))) {T t₀ : ℝ} (hT : 0 < T) (ht₀ : 0 < t₀) :
    (ballProblem y₀ T t₀).Hypotheses where
  isOpen_Ω := isOpen_ball
  isBounded_Ω := isBounded_ball
  measurable_k := measurable_const
  k_bounds := ⟨1, 1, one_pos, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  memLp_y₀ := hy₀
  growth_sign := fun s hs => by
    change s ≠ 1 / 5 at hs
    change (1 / 5 - s) * (s - 1 / 5) < 0
    have h := pow_pos (abs_pos.2 (sub_ne_zero.2 hs)) 2
    rw [sq_abs] at h
    nlinarith
  lipschitzOnWith_d := fun _ => ⟨1, (LipschitzWith.of_dist_le_mul fun x y => by
    change dist (1 / 5 - x) (1 / 5 - y) ≤ ((1 : NNReal) : ℝ) * dist x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul,
      show (1 : ℝ) / 5 - x - (1 / 5 - y) = -(x - y) by ring, abs_neg]).lipschitzOnWith⟩
  M₀_pos := one_pos
  T_pos := hT
  controlCost_pos := one_pos
  sMinus_pos := by norm_num [ballProblem]
  t₀_pos := ht₀

/-! ### An instance with explicit penalized solutions -/

/-- With `y₀ ≡ 0`, `T = 1` and `t₀ = 2` the floor never applies and the zero supply stays below
the ceiling. -/
theorem late_inWindow :
    InWindow (ballProblem (fun _ => 0) 1 2).sPlus (ballProblem (fun _ => 0) 1 2).sMinus
      (ballProblem (fun _ => 0) 1 2).t₀ (ballProblem (fun _ => 0) 1 2).T
      (drugConcentration (ballProblem (fun _ => 0) 1 2).M₀ fun _ => 0) := by
  refine ⟨fun t _ => ?_, fun t ht => ?_⟩
  · change drugConcentration 1 (fun _ => 0) t ≤ 4 / 5
    simp only [drugConcentration_eq_integral, mul_zero, intervalIntegral.integral_zero]
    norm_num
  · change t ∈ Ioo (2 : ℝ) 1 at ht
    exact absurd (ht.1.trans ht.2) (by norm_num)

theorem late_cost_zero :
    (ballProblem (fun _ => 0) 1 2).cost (fun _ _ => 0) (fun _ => 0) = 0 := by
  simp [Problem.cost]

theorem late_admissible :
    (ballProblem (fun _ => 0) 1 2).IsAdmissible (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) :=
  ⟨memLp_const _, isWeakSolution_zero (Eventually.of_forall fun _ => rfl), late_inWindow⟩

/-- Condition (6) holds: `(1 - e^{-1}) / (1 - e^{-2}) · 2/5 ≤ 4/5`. -/
theorem late_compatible : (ballProblem (fun _ => 0) 1 2).WindowCompatible := by
  change (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) * (2 / 5) ≤ 4 / 5
  have h12 : exp (-1 * 2) ≤ exp (-1 * 1) := exp_le_exp.2 (by norm_num)
  have h2 : exp (-1 * 2) < 1 := exp_lt_one_iff.2 (by norm_num)
  have hr : (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have hr0 : 0 ≤ (1 - exp (-1 * 1)) / (1 - exp (-1 * 2)) :=
    div_nonneg (by linarith [exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) * 1 < 0)]) (by linarith)
  nlinarith

/-- The zero triple solves every penalized problem of this instance. -/
theorem late_isPenaltyOptimal (ε : ℝ) (hε : 0 < ε) :
    (ballProblem (fun _ => 0) 1 2).IsPenaltyOptimal ε (fun _ _ => 0) (fun _ _ => 0)
      (fun _ => 0) := by
  refine ⟨⟨memLp_const _, isWeakSolution_zero (Eventually.of_forall fun _ => rfl)⟩,
    fun y' g' u' _ _ => ?_⟩
  rw [Problem.penalizedCost_eq_cost _ late_inWindow, late_cost_zero]
  exact (Problem.cost_nonneg _ (by norm_num [ballProblem]) _ _).trans
    (Problem.cost_le_penalizedCost _ hε _ _)

/-- Every conclusion on the explicit instance. Along the sequence `εₘ`, which is positive and tends
to `0`, the limit triple solves Problem (P) with cost `0`. The limit supply is weakly zero: its
pairing with every `v ∈ L²(0, 1)` vanishes. The limit density vanishes in `L²(Q)`, and the limit
concentration vanishes in `L²(0, 1)`. -/
example : ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∃ y g u, (ballProblem (fun _ => 0) 1 2).IsOptimal y g u ∧
      (ballProblem (fun _ => 0) 1 2).cost y u = 0 ∧
      (∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioo 0 1)) → ∫ t in Ioo 0 1, u t * v t = 0) ∧
      ∫ p in cylinder (ball 0 1) 1, y p.1 p.2 ^ 2 = 0 ∧
      ∫ t in Ioo 0 1, drugConcentration 1 u t ^ 2 = 0 := by
  obtain ⟨ε, hε, hεt, y, g, u, hopt, hweak, hY, hs⟩ := exists_tendsto_isOptimal
    (ballProblem (fun _ => 0) 1 2) (ballProblem_hypotheses (memLp_const 0) one_pos two_pos)
    late_compatible (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ => 0) late_isPenaltyOptimal
  change ∀ v : ℝ → ℝ, MemLp v 2 (volume.restrict (Ioo 0 1)) →
    Tendsto (fun m => ∫ t in Ioo 0 1, (0 : ℝ) * v t) atTop (𝓝 (∫ t in Ioo 0 1, u t * v t))
    at hweak
  change Tendsto (fun m => ∫ p in cylinder (ball 0 1) 1, ((0 : ℝ) - y p.1 p.2) ^ 2) atTop
    (𝓝 0) at hY
  change Tendsto (fun m => ∫ t in Ioo 0 1,
    (drugConcentration 1 (fun _ => 0) t - drugConcentration 1 u t) ^ 2) atTop (𝓝 0) at hs
  refine ⟨ε, hε, hεt, y, g, u, hopt, ?_, fun v hv => ?_, ?_, ?_⟩
  · refine le_antisymm ?_ (Problem.cost_nonneg _ (by norm_num [ballProblem]) _ _)
    exact (hopt.2 _ _ _ late_admissible).trans_eq late_cost_zero
  · have h := hweak v hv
    simp only [zero_mul, integral_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · have h : Tendsto (fun _ : ℕ => ∫ p in cylinder (ball 0 1) 1, y p.1 p.2 ^ 2) atTop (𝓝 0) := by
      simpa using hY
    exact tendsto_nhds_unique tendsto_const_nhds h
  · have hz : drugConcentration 1 (fun _ => (0 : ℝ)) = fun _ => 0 := by
      funext t; simp [drugConcentration_eq_integral]
    have h : Tendsto (fun _ : ℕ => ∫ t in Ioo 0 1, drugConcentration 1 u t ^ 2) atTop (𝓝 0) := by
      simpa [hz] using hs
    exact tendsto_nhds_unique tendsto_const_nhds h

/-! ### A nondegenerate instance -/

/-- Condition (6) for `y₀ ≡ 1`, `T = 2` and `t₀ = 1`, where the floor `s₋ = 2/5` is active on
`(1, 2)`. -/
theorem active_compatible : (ballProblem (fun _ => 1) 2 1).WindowCompatible := by
  change (1 - exp (-1 * 2)) / (1 - exp (-1 * 1)) * (2 / 5) ≤ 4 / 5
  have he : exp (-1 * 2) = exp (-1 * 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
  have h1 : exp (-1 * 1) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h0 := exp_pos (-1 * 1)
  rw [he]
  generalize exp (-1 * 1) = e at h1 h0 ⊢
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg (1 - e)]

/-- On the nondegenerate instance, any family of solutions of the penalized problems yields a
solution of Problem (P), approximated along `εₘ → 0⁺`: the total doses `∫_{(0, 2)} U εₘ` converge
to the dose of the limit supply, the densities converge in `L²(Q)` and the concentrations in
`L²(0, 2)`. -/
example (Y : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (G : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (U : ℝ → ℝ → ℝ)
    (hYGU : ∀ ε, 0 < ε → (ballProblem (fun _ => 1) 2 1).IsPenaltyOptimal ε (Y ε) (G ε) (U ε)) :
    ∃ ε : ℕ → ℝ, (∀ m, 0 < ε m) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ y g u, (ballProblem (fun _ => 1) 2 1).IsOptimal y g u ∧
        InWindow (4 / 5) (2 / 5) 1 2 (drugConcentration 1 u) ∧
        Tendsto (fun m => ∫ t in Ioo 0 2, U (ε m) t) atTop (𝓝 (∫ t in Ioo 0 2, u t)) ∧
        Tendsto (fun m => ∫ p in cylinder (ball 0 1) 2, (Y (ε m) p.1 p.2 - y p.1 p.2) ^ 2)
          atTop (𝓝 0) ∧
        Tendsto (fun m => ∫ t in Ioo 0 2,
          (drugConcentration 1 (U (ε m)) t - drugConcentration 1 u t) ^ 2) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 2)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨ε, hε, hεt, y, g, u, hopt, hweak, hY, hs⟩ := exists_tendsto_isOptimal
    (ballProblem (fun _ => 1) 2 1) (ballProblem_hypotheses (memLp_const 1) two_pos one_pos)
    active_compatible Y G U hYGU
  refine ⟨ε, hε, hεt, y, g, u, hopt, hopt.1.2.2, ?_, hY, hs⟩
  have h := hweak (fun _ => 1) (memLp_const 1)
  simp only [mul_one] at h
  exact h

end DomainsTest.Biology.CancerGenomics.DrugWindowTumorControlExistsTendstoIsOptimal
