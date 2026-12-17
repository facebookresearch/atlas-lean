/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BirthDeathReversibility
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Stationary
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Time reversal on two states and on a countably infinite state space -/

namespace MathlibExtTest.Probability.BirthDeathReversibility

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal Topology

-- There are no nonneighboring distinct states on {0,1}. The observable law need not be
-- uniform: marginal odds of 3:1 give the inverse transition odds, even at a macroscopic lag.
private abbrev Two := ↥(Iic (1 : ℕ))
private abbrev lo : Two := ⟨0, by decide⟩
private abbrev hi : Two := ⟨1, by decide⟩

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℝ → Ω → Two) (mX : ∀ t, StronglyMeasurable (X t))
    (P : ℝ≥0 → Kernel Two Two) [∀ h, IsMarkovKernel (P h)]
    (markov : ∀ (t : ℝ) (h : ℝ≥0) (k : Two),
      μ[fun ω ↦ if X (t + h) ω = k then (1 : ℝ) else 0 | Filtration.natural X mX t] =ᵐ[μ]
        fun ω ↦ (P h (X t ω) {k}).toReal)
    (hold : ∀ᵐ ω ∂μ, ∀ t : ℝ, ∃ ε > (0 : ℝ), ∀ u ∈ Ico t (t + ε), X u ω = X t ω)
    (finite : ∀ᵐ ω ∂μ, ∀ a b : ℝ, {t | t ∈ Icc a b ∧ ¬ContinuousAt (fun u ↦ X u ω) t}.Finite)
    (same : ∀ t, IdentDistrib (X 0) (X t) μ μ)
    (mass₀ : μ.real {ω | X 0 ω = lo} = 3 / 4) (mass₁ : μ.real {ω | X 0 ω = hi} = 1 / 4)
    (h : ℝ≥0) : (P h hi {lo}).toReal = 3 * (P h lo {hi}).toReal ∧
      IdentDistrib (fun ω (i : Fin 3) ↦ X (![2, -1, 2] i) ω)
        (fun ω (i : Fin 3) ↦ X (![-1, 2, -1] i) ω) μ μ := by
  obtain ⟨balance, reflect⟩ := BirthDeathReversal.balance_and_reflection _ μ X mX P markov
    hold finite (fun i j far ↦ by
      have hi : i.val ≤ 1 := i.property
      have hj : j.val ≤ 1 := j.property
      omega) same
  constructor
  · have eq := congrArg ENNReal.toReal (balance h lo hi)
    simp only [ENNReal.toReal_mul] at eq
    rw [measureReal_def] at mass₀ mass₁
    rw [mass₀, mass₁] at eq
    linarith
  · have e : (fun i : Fin 3 ↦ (1 : ℝ) - ![2, -1, 2] i) = ![-1, 2, -1] := by
      funext i; fin_cases i <;> norm_num
    simpa only [← e] using reflect 3 ![2, -1, 2] 1

-- A concrete reducible model even on the whole countable state space: sample an initial law
-- and keep the state fixed. Verify the natural-past conditional expectation, not just
-- a transition rule from an individual state. All reflection times are allowed.
example (S : Set ℕ) (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) (t : Fin n → ℝ) (τ : ℝ) :
    let X : ℝ → S → S := fun _ ↦ id
    IdentDistrib (fun ω i ↦ X (t i) ω) (fun ω i ↦ X (τ - t i) ω) μ μ := by
  classical
  let X : ℝ → S → S := fun _ ↦ id
  have mx (s : ℝ) : StronglyMeasurable (X s) := measurable_id.stronglyMeasurable
  refine (BirthDeathReversal.balance_and_reflection S μ X mx (fun _ ↦ Kernel.id)
    ?_ ?_ ?_ ?_ ?_).2 n t τ
  · intro s h k
    let E := {ω : S | ω = k}
    let F := Filtration.natural X mx
    have mE : MeasurableSet[F s] E :=
      (Filtration.stronglyAdapted_natural mx s).measurable (measurableSet_singleton k)
    have eq := condExp_of_stronglyMeasurable (μ := μ) (F.le s)
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator mE)
      ((integrable_const _).indicator (F.le s _ mE))
    have key : E.indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ if X (s + h) ω = k then 1 else 0 := by
      funext ω; simp [E, X, Set.indicator_apply]
    rw [← key, eq]
    exact .of_forall fun ω ↦ by
      simp [X, E, Kernel.id_apply, Set.indicator_apply]; split_ifs <;> simp
  · exact .of_forall fun _ _ ↦ ⟨1, by norm_num, fun _ _ ↦ rfl⟩
  · exact .of_forall fun _ a b ↦ by simp [X, continuousAt_const]
  · intro i j far
    have ne : i ≠ j := by rintro rfl; omega
    simp [Kernel.id_apply, ne]
  · exact fun _ ↦ IdentDistrib.refl measurable_id.aemeasurable


-- Stationarity alone is not enough. The rate-one directed cycle on three states has the
-- uniform stationary law, but its 2 → 0 edge skips a neighbor. At small positive lags that
-- transition is strictly more probable than its reverse.
private def cycleRate : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if j = i then -1 else if j = i + 1 then 1 else 0

private lemma cycle_generator : IsRateMatrix cycleRate where
  nonneg_of_ne := by intro i j h; simp only [cycleRate, Ne.symm h, ite_false]; split <;> norm_num
  sum_row := by intro i; fin_cases i <;> norm_num [Fin.sum_univ_three, cycleRate]

example : IsRateMatrix cycleRate ∧
    (∀ t : ℝ≥0, (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ᵥ* ctmcTransition cycleRate t =
      (fun _ ↦ 1 / 3)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ctmcTransition cycleRate t 0 2 < ctmcTransition cycleRate t 2 0) := by
  refine ⟨cycle_generator, ?_, ?_⟩
  · have eq : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ᵥ* cycleRate = 0 := by
      ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three, cycleRate]
    exact fun t ↦ (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition _ _).mp eq t
  · have d : HasDerivAt (ctmcTransition cycleRate) cycleRate 0 := by
      simpa only [ctmcTransition_zero, Matrix.one_mul] using
        hasDerivAt_ctmcTransition_forward cycleRate 0
    have de (i j : Fin 3) := hasDerivAt_pi.mp (hasDerivAt_pi.mp d i) j
    have hdiff := (de 2 0).sub (de 0 2)
    have limit := hdiff.tendsto_slope_zero_right
    have pos : 0 < cycleRate 2 0 - cycleRate 0 2 := by norm_num [cycleRate]
    filter_upwards [limit.eventually_const_lt pos, self_mem_nhdsWithin] with t le ht
    have ht' : 0 < t := ht
    simp only [zero_add, Pi.sub_apply, ctmcTransition_zero, Matrix.one_apply, Fin.reduceEq,
      ite_false, sub_self, sub_zero, smul_eq_mul] at le
    exact sub_pos.mp (pos_of_mul_pos_right le (inv_nonneg.mpr ht'.le))

end MathlibExtTest.Probability.BirthDeathReversibility
