/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Basic.Real.ENatENNReal

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Algorithms.Lean.MarkovDecision.Diameter

/-- The trajectory law from `s` under the stationary deterministic policy `π`. -/
noncomputable def policyTrajectory {S A : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s : S) : Measure (ℕ → S) := by
  let κ : Kernel S S := Kernel.ofFunOfCountable
    (fun x => ∑ y, ENNReal.ofReal (M.prob x (π x) y) • Measure.dirac y)
  letI : IsMarkovKernel κ := ⟨fun x => by
    refine ⟨?_⟩
    change (∑ y, ENNReal.ofReal (M.prob x (π x) y) • Measure.dirac y) Set.univ = 1
    have h := congrFun (FunLike.coe_sum Finset.univ
      (fun y => ENNReal.ofReal (M.prob x (π x) y) • Measure.dirac y)) Set.univ
    simp only [Finset.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at h
    rw [h, ← ENNReal.ofReal_sum_of_nonneg (fun y _ => hM.1 x (π x) y),
      hM.2 x (π x), ENNReal.ofReal_one]⟩
  exact Kernel.trajMeasure (X := fun _ : ℕ => S) (Measure.dirac s)
    (fun n => κ.comap (fun x => x ⟨n, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply _))

/-- First positive visit to `t`, with `⊤` for a trajectory that never visits `t`. -/
noncomputable def hittingTime {S : Type*} (t : S) (ω : ℕ → S) : ℕ∞ :=
  hittingAfter (fun n ω => ω n) {t} 1 ω

/-- The extended nonnegative expectation of the positive hitting time. -/
noncomputable def expectedHittingTime {S A : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MDP S A ℝ) (hM : M.Stochastic) (π : S → A) (s t : S) : ℝ≥0∞ :=
  ∫⁻ ω, (hittingTime t ω).toENNReal ∂policyTrajectory M hM π s

/-- The supremum of pairwise optimal hitting times; the wanted result asserts attainment. -/
noncomputable def diameter {S A : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MDP S A ℝ) (hM : M.Stochastic) : ℝ≥0∞ :=
  ⨆ s, ⨆ t, ⨆ (_ : s ≠ t), ⨅ π : S → A, expectedHittingTime M hM π s t

/-- Every distinct ordered pair is connected almost surely by some stationary policy. -/
def Communicating {S A : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (M : MDP S A ℝ) (hM : M.Stochastic) : Prop :=
  ∀ s t, s ≠ t → ∃ π : S → A,
    ∀ᵐ ω ∂policyTrajectory M hM π s, hittingTime t ω < ⊤

/-- **Diameter of a finite Markov decision process.** For at least two states and a finite
nonempty action set, the largest pairwise minimum expected positive hitting time is in
`[1, ∞]`. Policies are stationary deterministic functions, chosen separately for each ordered
pair. The extrema are attained, and the diameter is infinite exactly when some ordered pair
cannot be connected almost surely by any such policy. Thus the MDP is communicating exactly
when its diameter is finite. Hitting times retain infinity on non-hitting paths, and their
expectations use the transition-induced probability law.

Nonempty actions are the standard MDP condition needed to run a policy. The measurable
singleton assumption equips the finite state set with its discrete sigma-algebra.

Sources: T. Jaksch, R. Ortner and P. Auer, "Near-optimal Regret Bounds for Reinforcement
Learning", JMLR 11 (2010), 1563–1600, Definition 1 and Appendix A (Theorem 14, Corollary 15,
Remark 16); P. Auer, T. Jaksch and R. Ortner, NeurIPS 21 (2008), Definition 1. -/
theorem_wanted diameter_spec {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (hS : 2 ≤ Fintype.card S) (M : MDP S A ℝ) (hM : M.Stochastic) :
    (∀ t : S, ∀ ω : ℕ → S,
      1 ≤ hittingTime t ω ∧
      (∀ n : ℕ, hittingTime t ω = n ↔
        1 ≤ n ∧ ω n = t ∧ ∀ k : ℕ, 1 ≤ k → k < n → ω k ≠ t) ∧
      (hittingTime t ω = ⊤ ↔ ∀ n : ℕ, 1 ≤ n → ω n ≠ t)) ∧
    (∀ s t : S, s ≠ t → ∃ π : S → A,
      expectedHittingTime M hM π s t = ⨅ ρ : S → A, expectedHittingTime M hM ρ s t) ∧
    (∃ s t : S, s ≠ t ∧
      diameter M hM = ⨅ π : S → A, expectedHittingTime M hM π s t) ∧
    1 ≤ diameter M hM ∧
    (diameter M hM = ⊤ ↔ ∃ s t : S, s ≠ t ∧
      ∀ π : S → A, ¬ (∀ᵐ ω ∂policyTrajectory M hM π s, hittingTime t ω < ⊤)) ∧
    (Communicating M hM ↔ diameter M hM < ⊤)

end Cslib.Algorithms.Lean.MarkovDecision.Diameter
