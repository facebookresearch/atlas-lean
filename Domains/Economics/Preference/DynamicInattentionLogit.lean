/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.DynamicInattention
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dynamic logit and the endogenous default bias

An absent payoff denotes `−∞`, not a finite payoff of zero. The continuation uses a real
bounded solution of the Bellman equations. An action with zero default probability therefore
has exactly zero logit mass.

## References

* [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
  decision-making* (§3.1, accepted manuscript pp. 12–13)][steiner2017inattention].
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace DynamicInattention

variable {A Y : Type*} {Θ : ℕ → Type*}

/-- Payoff functions for the logit problem. `none` represents `−∞`; `some` represents a finite
payoff. This type covers the biased payoffs of the paper, including zero default probabilities.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2, pp. 12–13)][steiner2017inattention]. -/
abbrev LogitPayoff (A Y : Type*) (Θ : ℕ → Type*) := ∀ t, History A Y Θ t → A → Option ℝ

/-- Real continuation values on current decision histories.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2, p. 12)][steiner2017inattention]. -/
abbrev Continuation (A Y : Type*) (Θ : ℕ → Type*) := ∀ t, History A Y Θ t → ℝ

namespace Model

variable (M : Model A Y Θ)

/-- The biased flow payoff `u + log q` at a history and action; at zero default mass it is
`none`, representing `−∞`. The log is used only for nonzero masses of a probability law.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, biased payoffs and log zero, pp. 12–13)][steiner2017inattention]. -/
noncomputable def biasedPayoff (q : DefaultRule A Y) : LogitPayoff A Y Θ :=
  fun t w a => if q t w.2 a = 0 then none else
    some (M.flow t w.1 (fun i => (w.2 i).1) a + Real.log (q t w.2 a).toReal)

variable [Fintype A] [Fintype Y] [∀ t, Fintype (Θ t)]

/-- The conditional expectation of next period's continuation value after a given action.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2, p. 12)][steiner2017inattention]. -/
noncomputable def expectedContinuation (V : Continuation A Y Θ) (t : ℕ)
    (w : History A Y Θ t) (a : A) : ℝ :=
  ∑ w', (M.transition t w a w').toReal * V (t+1) w'

/-- The exponential weight of a logit action. An unavailable action has zero weight even
when its continuation would otherwise be attractive.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2 and Theorem 1, pp. 12–13)][steiner2017inattention]. -/
noncomputable def logitWeight (v : LogitPayoff A Y Θ) (V : Continuation A Y Θ) (t : ℕ)
    (w : History A Y Θ t) (a : A) : ℝ :=
  match v t w a with
  | none => 0
  | some u => Real.exp (u + M.discount (t+1) * M.expectedContinuation V t w a)

/-- The exponential weight for `u + log q` factors into the default mass and the exponential
of gross payoff plus discounted continuation. The identity also holds at zero default mass.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2 and Eq. (23), pp. 12–13, 35)][steiner2017inattention]. -/
lemma biasedLogitWeight (q : DefaultRule A Y) (V : Continuation A Y Θ) (t : ℕ)
    (w : History A Y Θ t) (a : A) :
    M.logitWeight (M.biasedPayoff q) V t w a = (q t w.2 a).toReal *
      Real.exp (M.flow t w.1 (fun i => (w.2 i).1) a +
        M.discount (t+1) * M.expectedContinuation V t w a) := by
  by_cases h : q t w.2 a = 0
  · simp [logitWeight, biasedPayoff, h]
  · have hq : 0 < (q t w.2 a).toReal :=
      ENNReal.toReal_pos h (PMF.apply_ne_top _ _)
    simp only [logitWeight, biasedPayoff, ite_eq_right h]
    rw [add_right_comm, Real.exp_add, Real.exp_log hq, mul_comm]

/-- The normalizing sum is strictly positive at every history for biased payoffs: each
PMF has an action of positive mass and finite gross and continuation values.

Source: derived from [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia
and delay in decision-making* (§3.1, Definition 2, pp. 12–13)][steiner2017inattention]. -/
lemma biasedNormalizer_pos (q : DefaultRule A Y) (V : Continuation A Y Θ)
    (t : ℕ) (w : History A Y Θ t) :
    0 < ∑ a, M.logitWeight (M.biasedPayoff q) V t w a := by
  obtain ⟨a, ha⟩ := (q t w.2).support_nonempty
  have hap : 0 < (q t w.2 a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ha) (PMF.apply_ne_top _ _)
  simp only [M.biasedLogitWeight]
  apply Finset.sum_pos' (fun i _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
  exact ⟨a, Finset.mem_univ _, mul_pos hap (Real.exp_pos _)⟩

/-- The bounded continuation value solves the log-sum-exp Bellman equations. Requiring a
strictly positive normalizer prevents a junk real logarithm when every payoff is unavailable.
Boundedness selects the infinite-horizon continuation, rather than an arbitrary solution
of backward recurrences without a terminal boundary condition.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2 and Eq. (4), p. 12)][steiner2017inattention]. -/
def IsBellmanContinuation (v : LogitPayoff A Y Θ) (V : Continuation A Y Θ) : Prop :=
  (∃ K : ℝ, ∀ t w, |V t w| ≤ K) ∧ ∀ t w,
    let Z := ∑ a, M.logitWeight v V t w a
    0 < Z ∧ V t w = Real.log Z

/-- A logit choice rule normalizes the exponential weights of a bounded Bellman continuation.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Definition 2, p. 12)][steiner2017inattention]. -/
def IsDynamicLogit (v : LogitPayoff A Y Θ) (V : Continuation A Y Θ)
    (p : ChoiceRule A Y Θ) : Prop :=
  M.IsBellmanContinuation v V ∧ ∀ t w a,
    (p t w a).toReal = M.logitWeight v V t w a / ∑ b, M.logitWeight v V t w b

/-- The first-period value averages the first continuation value over the prior at the empty
node, before a signal or action has occurred.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, definition of the initial value, p. 12)][steiner2017inattention]. -/
noncomputable def initialLogitValue (V : Continuation A Y Θ) : ℝ :=
  ∑ θ, (M.prior 0 θ).toReal * V 0 (θ, Fin.elim0)

/-- The default maximizes the initial biased logit value. Every alternative default must have
a bounded continuation, and every such value must be no larger. This compares genuine Bellman
values rather than allowing a missing solution to satisfy optimality vacuously.

Source: [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia and delay in
 decision-making* (§3.1, Theorem 1, p. 13)][steiner2017inattention]. -/
def IsOptimalDefault (q : DefaultRule A Y) (V : Continuation A Y Θ) : Prop :=
  M.IsBellmanContinuation (M.biasedPayoff q) V ∧
  (∀ r : DefaultRule A Y, ∃ W, M.IsBellmanContinuation (M.biasedPayoff r) W) ∧
  ∀ (r : DefaultRule A Y) (W : Continuation A Y Θ),
    M.IsBellmanContinuation (M.biasedPayoff r) W → M.initialLogitValue W ≤ M.initialLogitValue V

/-- A bounded Bellman continuation for biased payoffs determines a logit choice rule.
The rule is a probability law because the weights are nonnegative and their sum is positive.

Source: derived from [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia
and delay in decision-making* (§3.1, Definition 2, p. 12)][steiner2017inattention]. -/
noncomputable def defaultLogitRule (q : DefaultRule A Y) (V : Continuation A Y Θ) :
    ChoiceRule A Y Θ := fun t w => by
  let f : A → ℝ := fun a => M.logitWeight (M.biasedPayoff q) V t w a
  have hf (a : A) : 0 ≤ f a := by
    dsimp [f]
    rw [M.biasedLogitWeight]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hz : 0 < ∑ a, f a := M.biasedNormalizer_pos q V t w
  exact PMF.ofFintype (fun a => ENNReal.ofReal (f a / ∑ b, f b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (hf a) hz.le),
      ← Finset.sum_div, div_self hz.ne', ENNReal.ofReal_one])

/-- The probability rule obtained by normalization satisfies the logit equations when the
continuation satisfies Bellman's equation.

Source: derived from [Steiner, Stewart and Matějka, *Rational inattention dynamics: inertia
and delay in decision-making* (§3.1, Definition 2, p. 12)][steiner2017inattention]. -/
lemma isDynamicLogit_defaultLogitRule (q : DefaultRule A Y) (V : Continuation A Y Θ)
    (h : M.IsBellmanContinuation (M.biasedPayoff q) V) :
    M.IsDynamicLogit (M.biasedPayoff q) V (M.defaultLogitRule q V) := by
  refine ⟨h, fun t w a => ?_⟩
  rw [defaultLogitRule, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (by
    change 0 ≤ M.logitWeight (M.biasedPayoff q) V t w a
    rw [M.biasedLogitWeight]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (M.biasedNormalizer_pos q V t w).le

end Model

end DynamicInattention
