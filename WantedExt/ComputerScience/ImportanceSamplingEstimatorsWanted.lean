/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.MarkovRewardProcess
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Importance-sampling estimators for off-policy evaluation

Finite-horizon estimators of Jiang and Li, *Doubly Robust Off-policy Value Evaluation for
Reinforcement Learning*, PMLR 48:652–661 (2016), §§3.1, 3.2.2 and 4.1, and Precup, Sutton and
Singh, *Eligibility Traces for Off-Policy Policy Evaluation*, ICML 2000, §§2–4.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex.OffPolicy

/-- A length-`H` trajectory: `H + 1` states, `H` actions and `H` observed real rewards.
Index `t : Fin H` corresponds to step `t + 1` in the sources. -/
abbrev Trajectory (S A : Type*) (H : ℕ) :=
  (Fin (H + 1) → S) × (Fin H → A) × (Fin H → ℝ)

/-- The state/action path law of `(μ, π)`, together with integrable rewards of conditional
mean `M.reward` given the current state and action. Rewards need not be deterministic. -/
def IsTrajectoryLaw {S A : Type*} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] {H : ℕ} (M : MDP S A ℝ)
    (μ : Convexity.StdSimplex ℝ S) (π : StochasticPolicy S A)
    (ν : Measure (Trajectory S A H)) : Prop :=
  IsProbabilityMeasure ν ∧
    (∀ (s : Fin (H + 1) → S) (a : Fin H → A),
      ν {τ | τ.1 = s ∧ τ.2.1 = a} = ENNReal.ofReal
        (μ.weights (s 0) * ∏ t : Fin H,
          π.prob (s t.castSucc) (a t) * M.prob (s t.castSucc) (a t) (s t.succ))) ∧
    (∀ t : Fin H, Integrable (fun τ => τ.2.2 t) ν) ∧
    (∀ (t : Fin H) (s : S) (a : A),
      ∫ τ in {τ | τ.1 t.castSucc = s ∧ τ.2.1 t = a}, τ.2.2 t ∂ν =
        M.reward s a * (ν {τ | τ.1 t.castSucc = s ∧ τ.2.1 t = a}).toReal)

/-- The observed `H`-step discounted return. -/
def discountedReturn {S A : Type*} {H : ℕ} (γ : ℝ) (τ : Trajectory S A H) : ℝ :=
  ∑ t : Fin H, γ ^ t.val * τ.2.2 t

/-- The target-to-behavior action-probability ratio at step `t + 1`. -/
noncomputable def actionRatio {S A : Type*} {H : ℕ} (π₀ π₁ : StochasticPolicy S A)
    (τ : Trajectory S A H) (t : Fin H) : ℝ :=
  π₁.prob (τ.1 t.castSucc) (τ.2.1 t) / π₀.prob (τ.1 t.castSucc) (τ.2.1 t)

/-- The product of the first `k` action ratios, including the empty product at `k = 0`. -/
noncomputable def cumulativeRatio {S A : Type*} {H : ℕ} (π₀ π₁ : StochasticPolicy S A)
    (τ : Trajectory S A H) (k : Fin (H + 1)) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : Fin H => t.val < k.val), actionRatio π₀ π₁ τ t

/-- The average of `n` real observations; estimators below require `n ≥ 1`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ i, x i) / (n : ℝ)

/-- The average cumulative ratio `w_k` on a dataset. -/
noncomputable def averageRatio {S A : Type*} {H n : ℕ} (π₀ π₁ : StochasticPolicy S A)
    (D : Fin n → Trajectory S A H) (k : Fin (H + 1)) : ℝ :=
  sampleMean (fun i => cumulativeRatio π₀ π₁ (D i) k)

/-- Scalar value, single-trajectory estimates, dataset averages and backward recursion.
The defining equations and the domains of the weighted estimates are specified below. -/
structure ImportanceSamplingEstimates (S A : Type*) (H n : ℕ) where
  /-- The target policy's finite-horizon value. -/
  value : ℝ
  /-- Trajectory-wise importance sampling. -/
  trajectoryIS : Trajectory S A H → ℝ
  /-- Step-wise importance sampling. -/
  stepIS : Trajectory S A H → ℝ
  /-- Trajectory-wise weighted importance sampling for a dataset member. -/
  trajectoryWIS : (Fin n → Trajectory S A H) → Fin n → ℝ
  /-- Step-wise weighted importance sampling for a dataset member. -/
  stepWIS : (Fin n → Trajectory S A H) → Fin n → ℝ
  /-- Dataset average of trajectory-wise importance sampling. -/
  meanIS : (Fin n → Trajectory S A H) → ℝ
  /-- Dataset average of step-wise importance sampling. -/
  meanStepIS : (Fin n → Trajectory S A H) → ℝ
  /-- Dataset average of trajectory-wise weighted importance sampling. -/
  meanWIS : (Fin n → Trajectory S A H) → ℝ
  /-- Dataset average of step-wise weighted importance sampling. -/
  meanStepWIS : (Fin n → Trajectory S A H) → ℝ
  /-- Backward value at index `t`, with `H - t` steps remaining. -/
  backward : Trajectory S A H → Fin (H + 1) → ℝ

/-- **Importance-sampling estimators for off-policy evaluation.** For stationary policies on
a finite MDP, a soft behavior policy `π₀`, a fixed target policy `π₁`, discount `γ ∈ [0, 1]`
and horizon `H ≥ 1`, specify trajectory-wise IS, step-wise IS and their weighted variants,
averaged over `n ≥ 1` independent behavior-policy trajectories. The target value is the
expectation of the observed discounted return under `ν₁`. The backward recursion has terminal
value zero and initial value equal to step-wise IS.

The finite state/action scope is that of Precup, Sutton and Singh (2000), §2, and the existing
MDP and policy APIs. `IsTrajectoryLaw` specifies the state/action path probabilities and the
conditional reward means; reward integrability makes the finite-horizon expectation meaningful.
The dataset joint law is the product of the behavior trajectory laws. `π₁` is fixed before
evaluating any dataset, as required by Jiang and Li (2016), §3.3. Weighted equations are specified
only when every average ratio they divide by is positive; softness alone does not ensure this.
Values outside those domains are unspecified. Unbiasedness, consistency and the connection to
sequential doubly robust estimation are separate results.

Sources: N. Jiang and L. Li, *Doubly Robust Off-policy Value Evaluation for Reinforcement
Learning*, PMLR 48:652–661 (2016), arXiv:1511.03722v3, §3.1, Eq. (1), §3.2.2, Eqs. (4)–(7),
and §4.1, Eq. (9); D. Precup, R. S. Sutton and S. Singh, *Eligibility Traces for Off-Policy Policy
Evaluation*, ICML 2000, §2, §3, Eqs. (2)–(3), and §4. -/
def_wanted importanceSamplingEstimators {S A : Type*} [Fintype S] [Nonempty S]
    [Fintype A] [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A] {H n : ℕ}
    (M : MDP S A ℝ) (hM : M.Stochastic) (μ : Convexity.StdSimplex ℝ S)
    (π₀ π₁ : StochasticPolicy S A) (hsoft : ∀ s a, 0 < π₀.prob s a)
    (γ : ℝ) (hγ : γ ∈ Set.Icc 0 1) (hH : 1 ≤ H) (hn : 1 ≤ n)
    (ν₀ ν₁ : Measure (Trajectory S A H))
    (hν₀ : IsTrajectoryLaw M μ π₀ ν₀) (hν₁ : IsTrajectoryLaw M μ π₁ ν₁)
    (νD : Measure (Fin n → Trajectory S A H)) (hD : νD = Measure.pi (fun _ => ν₀)) :
    { e : ImportanceSamplingEstimates S A H n //
      e.value = ∫ τ, discountedReturn γ τ ∂ν₁ ∧
      (∀ τ, e.trajectoryIS τ = cumulativeRatio π₀ π₁ τ (Fin.last H) *
        discountedReturn γ τ) ∧
      (∀ τ, e.stepIS τ = ∑ t : Fin H,
        γ ^ t.val * cumulativeRatio π₀ π₁ τ t.succ * τ.2.2 t) ∧
      (∀ D, e.meanIS D = sampleMean (fun i => e.trajectoryIS (D i))) ∧
      (∀ D, e.meanStepIS D = sampleMean (fun i => e.stepIS (D i))) ∧
      (∀ D, 0 < averageRatio π₀ π₁ D (Fin.last H) → ∀ i,
        e.trajectoryWIS D i =
          (cumulativeRatio π₀ π₁ (D i) (Fin.last H) /
            averageRatio π₀ π₁ D (Fin.last H)) * discountedReturn γ (D i)) ∧
      (∀ D, (∀ t : Fin H, 0 < averageRatio π₀ π₁ D t.succ) → ∀ i,
        e.stepWIS D i = ∑ t : Fin H, γ ^ t.val *
          (cumulativeRatio π₀ π₁ (D i) t.succ / averageRatio π₀ π₁ D t.succ) *
          (D i).2.2 t) ∧
      (∀ D, 0 < averageRatio π₀ π₁ D (Fin.last H) →
        e.meanWIS D = sampleMean (fun i => e.trajectoryWIS D i)) ∧
      (∀ D, (∀ t : Fin H, 0 < averageRatio π₀ π₁ D t.succ) →
        e.meanStepWIS D = sampleMean (fun i => e.stepWIS D i)) ∧
      (∀ τ, e.backward τ (Fin.last H) = 0) ∧
      (∀ τ (t : Fin H), e.backward τ t.castSucc =
        actionRatio π₀ π₁ τ t * (τ.2.2 t + γ * e.backward τ t.succ)) ∧
      (∀ τ, e.backward τ 0 = e.stepIS τ) }

end Cslib.Algorithms.Lean.MarkovDecision.Simplex.OffPolicy
