/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.QBellman
public import CSLibExt.MachineLearning.SarsaLambda
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits

/-!
# Hybrid model-based and model-free control in the two-step task

In each trial of the two-step task an agent chooses an action `a₁ ∈ {a_A, a_B}` in the first-stage
state `s_A`, moves to one of the second-stage states `s_B`, `s_C` with probabilities
`P(s' | s_A, a₁)`, chooses an action `a₂` there and receives a reward `r₂`; the first-stage reward
`r₁` is `0`. A model-free learner updates action values `Q_MF` by SARSA(λ) with eligibility traces
reset at each trial. A model-based learner computes the first-stage values by the Bellman equation
from the transition probabilities and the model-free second-stage values. The hybrid agent mixes
the two at the first stage with a weight `w` and chooses by a softmax rule with inverse temperature
`β`.

## Main definitions

* `TwoStepState`, `TwoStepAction`: the states `s_A`, `s_B`, `s_C` and the actions `a_A`, `a_B`.
* `twoStepModelBasedValue P Q a`: the model-based first-stage value `Q_MB(s_A, a)`.
* `twoStepMDP P`: the task as a Markov decision process with zero rewards.
* `twoStepNetValue w P Q`: the hybrid values `Q_net`.
* `twoStepChoiceProb β w P Q s a`: the softmax probability of choosing `a` in `s`.

## Main results

* `sarsaLambdaErrors_twoStep`, `sarsaLambdaTrial_twoStep`: in a trial through `s_A` and a
  second-stage state, SARSA(λ) has the errors `δ₁ = Q(s₂, a₂) - Q(s_A, a₁)` and
  `δ₂ = r₂ - Q(s₂, a₂)`, moves `Q(s₂, a₂)` by `α δ₂` and `Q(s_A, a₁)` by `α δ₁ + α λ δ₂`, and leaves
  every other value unchanged.
* `twoStepModelBasedValue_eq_qBellman`: the model-based value is the Q-form Bellman backup
  (`qBellman`) of the model-free values in the task's Markov decision process, undiscounted.
* `tendsto_twoStepChoiceProb_atTop`: as `β → ∞` the choice probabilities tend to the uniform
  probabilities on the actions of largest hybrid value, so to greedy choice.
* `tendsto_twoStepChoiceProb_nhds_zero`: as `β → 0` they tend to `1/2`, uniform choice.

## Implementation notes

* **Action values** are functions on state-action pairs, `Q : TwoStepState × TwoStepAction → ℝ`,
  as for `qMax` and `qBellman`. A trial is the SARSA(λ) episode
  `[(s_A, a₁, 0), (s₂, a₂, r₂)]` with traces `0` at its start (`sarsaLambdaTrial`). The trace decay
  is written `decay` in the code, as `λ` is a keyword of Lean.
* **Transition probabilities** are any real numbers `P a s'`; the results do not need them to sum
  to `1`, and they use only `P a s_B` and `P a s_C`. The weight `w` and the inverse temperature `β`
  are any real numbers.
* **Ties.** At a large inverse temperature the choice probabilities split evenly among the actions
  of largest hybrid value, so with a tie each tends to `1/2`; the source states the limit `1` for
  the action with the highest value.
* **Not formalized.** The drift of the second-stage reward probabilities and the simulations of
  reward rates against `w` are the task's design and the source's numerical findings; the results
  here hold for every reward.

## References

* W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
  Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".
* N. D. Daw, S. J. Gershman, B. Seymour, P. Dayan and R. J. Dolan, "Model-based influences on
  humans' choices and striatal prediction errors", Neuron 69 (2011), 1204–1215, Experimental
  Procedures, "Participants and behavioral task" and "Computational model of behavior".
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Neuroscience.TwoStepTask

open Filter Topology
open Cslib.MachineLearning.SarsaLambda Cslib.Algorithms.Lean.MarkovDecision

/-- **States of the two-step task.** The first-stage state `s_A` and the second-stage states `s_B`
and `s_C`.

Source: introduced here, for the states of the two-step task of W. Kool, F. A. Cushman and
S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016),
e1005090, Methods, "Computational model", which is stated there with three states across two
stages, the first-stage state `s_A` and the second-stage states `s_B` and `s_C`. -/
inductive TwoStepState where
  /-- The first-stage state `s_A`. -/
  | sA
  /-- The second-stage state `s_B`. -/
  | sB
  /-- The second-stage state `s_C`. -/
  | sC
  deriving DecidableEq, Inhabited

instance : Fintype TwoStepState where
  elems := {.sA, .sB, .sC}
  complete x := by cases x <;> simp

/-- **Actions of the two-step task.** The two actions `a_A` and `a_B` available in every state.

Source: introduced here, for the actions of the two-step task of W. Kool, F. A. Cushman and
S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016),
e1005090, Methods, "Computational model", which is stated there with the two actions `a_A` and
`a_B` in each state. -/
inductive TwoStepAction where
  /-- The action `a_A`. -/
  | aA
  /-- The action `a_B`. -/
  | aB
  deriving DecidableEq, Inhabited

instance : Fintype TwoStepAction where
  elems := {.aA, .aB}
  complete x := by cases x <;> simp

/-- **Model-based first-stage value.** For transition weights `P a s` (of moving from `s_A` to `s`
under the action `a`) and model-free action values `Q`, the value
`Q_MB(s_A, a) = P a s_B · max_b Q(s_B, b) + P a s_C · max_b Q(s_C, b)`, where `max_b Q(s, b)` is
the best action value in `s` (`qMax`). Any real values are allowed.

Source: introduced here, for the model-based values of W. Kool, F. A. Cushman and S. J. Gershman,
"When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090,
Methods, "Computational model", which are stated there by Bellman's equation for the first-stage
actions, with the transition probabilities known to the agent. -/
noncomputable def twoStepModelBasedValue (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) (a : TwoStepAction) : ℝ :=
  P a .sB * qMax Q .sB + P a .sC * qMax Q .sC

/-- **The two-step task as a Markov decision process.** For transition weights `P a s`, the
Markov decision process (`MDP`) with reward `0` for every state and action, with the weight
`P a s_B` from `s_A` to `s_B` and `P a s_C` from `s_A` to `s_C` under the action `a`, and no other
transitions. Any real values are allowed.

Source: introduced here, for the transition structure of the two-step task of W. Kool,
F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS Computational
Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there with the
first-stage reward `r₁ = 0` and transition probabilities `P(s' | s_A, a)` to the second-stage
states. -/
noncomputable def twoStepMDP (P : TwoStepAction → TwoStepState → ℝ) :
    MDP TwoStepState TwoStepAction ℝ where
  reward _ _ := 0
  prob s a s' := if s = .sA ∧ s' ≠ .sA then P a s' else 0

/-- **Hybrid action values.** For a weight `w`, transition weights `P` and model-free action
values `Q`, the values `Q_net(s_A, a) = w Q_MB(s_A, a) + (1 - w) Q(s_A, a)` at the first stage,
with `Q_MB` the model-based value (`twoStepModelBasedValue`), and `Q_net(s, a) = Q(s, a)` at the
second-stage states. Any real values are allowed.

Source: introduced here, for the values `Q_net` of W. Kool, F. A. Cushman and S. J. Gershman,
"When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090,
Methods, "Computational model", which are stated there for a weighting parameter `w` and with the
model-free values at the second stage. -/
noncomputable def twoStepNetValue (w : ℝ) (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) : TwoStepState × TwoStepAction → ℝ
  | (.sA, a) => w * twoStepModelBasedValue P Q a + (1 - w) * Q (.sA, a)
  | p => Q p

/-- **Hybrid softmax choice rule.** For an inverse temperature `β`, a weight `w`, transition
weights `P`, model-free action values `Q`, a state `s` and an action `a`, the probability
`exp (β Q_net(s, a)) / ∑_{a'} exp (β Q_net(s, a'))` of choosing `a` in `s` (`Real.softmax`), where
`Q_net` are the hybrid values (`twoStepNetValue`). Any real values are allowed.

Source: introduced here, for the decision rule of W. Kool, F. A. Cushman and S. J. Gershman, "When
does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090, Methods,
"Computational model", which is stated there as the softmax rule at both stages, with inverse
temperature `β`. -/
noncomputable def twoStepChoiceProb (β w : ℝ) (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) (s : TwoStepState) (a : TwoStepAction) : ℝ :=
  Real.softmax (fun b => β * twoStepNetValue w P Q (s, b)) a

/-! ### The model-free learner -/

/-- **The prediction errors of a trial.** Let $\alpha$ and $\lambda$ be real, let $Q$ be action
values, and let a trial choose $a_1$ in $s_A$, reach a second-stage state $s_2$, choose $a_2$ there
and receive the reward $r_2$, the first-stage reward being $0$. Then the SARSA(λ) errors of the
trial (`sarsaLambdaErrors`, from traces $0$) are $\delta_1 = Q(s_2, a_2) - Q(s_A, a_1)$ and
$\delta_2 = r_2 - Q(s_2, a_2)$.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model". -/
theorem sarsaLambdaErrors_twoStep (α decay : ℝ) (a₁ : TwoStepAction) {s₂ : TwoStepState}
    (hs₂ : s₂ ≠ .sA) (a₂ : TwoStepAction) (r₂ : ℝ) (Q : TwoStepState × TwoStepAction → ℝ) :
    sarsaLambdaErrors α decay [(.sA, a₁, 0), (s₂, a₂, r₂)] Q 0 =
      [Q (s₂, a₂) - Q (.sA, a₁), r₂ - Q (s₂, a₂)] := by
  rw [sarsaLambdaErrors_pair α decay (fun h => hs₂ (Prod.mk.inj h).1.symm), zero_add]

/-- **The updates of a trial in closed form.** Let $\alpha$ and $\lambda$ be real, let $Q$ be action
values, and let a trial choose $a_1$ in $s_A$, reach a second-stage state $s_2$, choose $a_2$ there
and receive the reward $r_2$, the first-stage reward being $0$. With
$\delta_1 = Q(s_2, a_2) - Q(s_A, a_1)$ and $\delta_2 = r_2 - Q(s_2, a_2)$, the trial's SARSA(λ)
updates (`sarsaLambdaTrial`) give $Q(s_A, a_1) + \alpha\delta_1 + \alpha\lambda\delta_2$ at
$(s_A, a_1)$, $Q(s_2, a_2) + \alpha\delta_2$ at $(s_2, a_2)$, and $Q(s, a)$ at every other pair.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which states that both
values are updated at the second stage, the first-stage value with the second-stage error weighted
by $\lambda$. -/
theorem sarsaLambdaTrial_twoStep (α decay : ℝ) (a₁ : TwoStepAction) {s₂ : TwoStepState}
    (hs₂ : s₂ ≠ .sA) (a₂ : TwoStepAction) (r₂ : ℝ) (Q : TwoStepState × TwoStepAction → ℝ) :
    sarsaLambdaTrial α decay [(.sA, a₁, 0), (s₂, a₂, r₂)] Q = fun p =>
      if p = (.sA, a₁) then
        Q (.sA, a₁) + α * (Q (s₂, a₂) - Q (.sA, a₁)) + α * decay * (r₂ - Q (s₂, a₂))
      else if p = (s₂, a₂) then Q (s₂, a₂) + α * (r₂ - Q (s₂, a₂))
      else Q p := by
  rw [sarsaLambdaTrial_pair α decay (fun h => hs₂ (Prod.mk.inj h).1.symm)]
  simp only [zero_add]

/-! ### The model-based learner -/

/-- **The model-based value is a Bellman backup.** For transition weights $P$, model-free action
values $Q$ and an action $a$, the model-based value $Q_{\mathrm{MB}}(s_A, a)$
(`twoStepModelBasedValue`) is the undiscounted Q-form Bellman backup (`qBellman`) of $Q$ at
$(s_A, a)$ in the task's Markov decision process (`twoStepMDP`).

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which defines the
model-based values in terms of Bellman's equation. -/
theorem twoStepModelBasedValue_eq_qBellman (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) (a : TwoStepAction) :
    twoStepModelBasedValue P Q a = qBellman (twoStepMDP P) 1 Q (.sA, a) := by
  have huniv : (Finset.univ : Finset TwoStepState) = {.sA, .sB, .sC} := rfl
  rw [qBellman_apply, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [twoStepModelBasedValue, twoStepMDP, qMax]

/-! ### The choice rule at the limits of the inverse temperature -/

/-- **Greedy choice at a large inverse temperature.** For a weight $w$, transition weights $P$,
model-free action values $Q$, a state $s$ and an action $a$, let $m$ be the number of actions of
largest hybrid value $Q_{\mathrm{net}}(s, \cdot)$ (`twoStepNetValue`). As the inverse temperature
$\beta$ tends to $\infty$, the probability of choosing $a$ in $s$ (`twoStepChoiceProb`) tends to
$1/m$ if $a$ has the largest hybrid value, and to $0$ otherwise.

Source's version: when $\beta \to \infty$ the probability of the action with the highest expected
value tends to $1$.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model". -/
theorem tendsto_twoStepChoiceProb_atTop (w : ℝ) (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) (s : TwoStepState) (a : TwoStepAction) :
    Tendsto (fun β => twoStepChoiceProb β w P Q s a) atTop
      (𝓝 (if ∀ b, twoStepNetValue w P Q (s, b) ≤ twoStepNetValue w P Q (s, a) then
        ((Finset.univ.filter fun c =>
          ∀ b, twoStepNetValue w P Q (s, b) ≤ twoStepNetValue w P Q (s, c)).card : ℝ)⁻¹
        else 0)) := by
  classical
  set q : TwoStepAction → ℝ := fun b => twoStepNetValue w P Q (s, b) with hq
  have h := (Real.tendsto_softmax_neg_div_nhdsGT_zero (fun b => -q b) a).comp
    tendsto_inv_atTop_nhdsGT_zero
  have hval : (if ∀ j, -q a ≤ -q j then
        ((Finset.univ.filter fun j => ∀ l, -q j ≤ -q l).card : ℝ)⁻¹ else 0) =
      (if ∀ b, q b ≤ q a then ((Finset.univ.filter fun c => ∀ b, q b ≤ q c).card : ℝ)⁻¹
        else 0) := by
    simp only [neg_le_neg_iff]
  rw [hval] at h
  refine h.congr fun β => ?_
  simp only [Function.comp_apply, neg_neg, div_inv_eq_mul, mul_comm, twoStepChoiceProb, hq]

/-- **Uniform choice at a small inverse temperature.** For a weight $w$, transition weights $P$,
model-free action values $Q$, a state $s$ and an action $a$, the probability of choosing $a$ in $s$
(`twoStepChoiceProb`) tends to $1/2$ as the inverse temperature $\beta$ tends to $0$.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which states that for
$\beta \to 0$ the probabilities over actions become uniform. -/
theorem tendsto_twoStepChoiceProb_nhds_zero (w : ℝ) (P : TwoStepAction → TwoStepState → ℝ)
    (Q : TwoStepState × TwoStepAction → ℝ) (s : TwoStepState) (a : TwoStepAction) :
    Tendsto (fun β => twoStepChoiceProb β w P Q s a) (𝓝 0) (𝓝 (1 / 2)) := by
  have hc : Continuous fun β : ℝ => twoStepChoiceProb β w P Q s a := by
    unfold twoStepChoiceProb Real.softmax
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).div
      (continuous_finsetSum _ fun b _ => Real.continuous_exp.comp
        (continuous_id.mul continuous_const)) fun β => (Real.sum_exp_pos _).ne'
  have h0 : twoStepChoiceProb 0 w P Q s a = 1 / 2 := by
    have huniv : (Finset.univ : Finset TwoStepAction) = {.aA, .aB} := rfl
    simp only [twoStepChoiceProb, Real.softmax, zero_mul, Real.exp_zero, huniv]
    rw [Finset.sum_pair (by decide)]
    norm_num
  simpa [h0] using hc.tendsto 0

end Domains.Biology.Neuroscience.TwoStepTask
