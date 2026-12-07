/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring

/-!
# SARSA(λ) with accumulating eligibility traces

A tabular SARSA(λ) learner keeps action values `Q(s, a)` and eligibility traces `e(s, a)` for the
pairs of a state type `S` and an action type `A`. An episode is the list of its steps
`(s_i, a_i, r_i)`: the visited state-action pairs and the reward received after each. At step `i`
the trace of the visited pair is increased by `1`, the temporal-difference error
`δ_i = r_i + Q(s_{i+1}, a_{i+1}) - Q(s_i, a_i)` is formed with the current values, where the value
of the next pair is `0` after the last step, every pair is updated by
`Q(s, a) ← Q(s, a) + α δ_i e(s, a)`, and all traces are then multiplied by `λ`.

## Main definitions

* `sarsaLambdaEpisode α λ steps Q e`: the action values after the episode, from values `Q` and
  traces `e`.
* `sarsaLambdaErrors α λ steps Q e`: the temporal-difference errors of its steps.
* `sarsaLambdaTrial α λ steps Q`: the episode with traces reset to `0` at its start.

## Main results

* `sarsaLambdaTrial_pair`, `sarsaLambdaErrors_pair`: for a two-step episode through distinct
  pairs `p₁ ≠ p₂`, the trial moves `Q(p₂)` by `α δ₂` and `Q(p₁)` by `α δ₁ + α λ δ₂`, where
  `δ₁ = r₁ + Q(p₂) - Q(p₁)` and `δ₂ = r₂ - Q(p₂)` are its errors, in terms of the values before the
  trial.
* `sarsaLambdaEpisode_cons_zero`: with `λ = 0` and zero traces each step changes only the value of
  its own pair, by `α δ_i`.

## Implementation notes

The traces accumulate: a pair visited twice in an episode has a trace above `1`. The decay
parameter is written `decay` in the code, as `λ` is a keyword of Lean.

## References

* W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
  Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.SarsaLambda

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- **Value of the next visited pair.** For action values `Q` and the remaining steps of an
episode, `Q(s', a')` for the pair `(s', a')` of the first remaining step, and `0` when no step
remains.

Source: introduced here, for the value `Q(s_{i+1}, a_{i+1})` in the reward prediction error of
W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model", which is stated there
for the two stages of a trial of the two-step task, the second stage having no successor. -/
def sarsaLambdaNext (Q : S × A → ℝ) : List (S × A × ℝ) → ℝ
  | [] => 0
  | (s', a', _) :: _ => Q (s', a')

omit [DecidableEq S] [DecidableEq A] in
@[simp] private theorem sarsaLambdaNext_nil (Q : S × A → ℝ) : sarsaLambdaNext Q [] = 0 := rfl

omit [DecidableEq S] [DecidableEq A] in
@[simp] private theorem sarsaLambdaNext_cons (Q : S × A → ℝ) (s : S) (a : A) (r : ℝ)
    (rest : List (S × A × ℝ)) : sarsaLambdaNext Q ((s, a, r) :: rest) = Q (s, a) := rfl

/-- **SARSA(λ) action values after an episode.** For a learning rate `α`, a trace decay `λ`, the
steps `(s_i, a_i, r_i)` of an episode, action values `Q` and eligibility traces `e`, the action
values after the episode: at each step the trace of the visited pair `(s_i, a_i)` is increased by
`1`, every pair is updated by `Q(s, a) ← Q(s, a) + α δ_i e(s, a)` with the temporal-difference
error `δ_i = r_i + Q(s_{i+1}, a_{i+1}) - Q(s_i, a_i)`, where `Q(s_{i+1}, a_{i+1})` is `0` after the
last step (`sarsaLambdaNext`), and all traces are then multiplied by `λ`.

Source: introduced here, for the model-free SARSA(λ) learner of W. Kool, F. A. Cushman and
S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016),
e1005090, Methods, "Computational model", which is stated there for the two stages of a trial of
the two-step task, with traces set to `0` at the beginning of each trial. -/
noncomputable def sarsaLambdaEpisode (α decay : ℝ) :
    List (S × A × ℝ) → (S × A → ℝ) → (S × A → ℝ) → S × A → ℝ
  | [], Q, _ => Q
  | (s, a, r) :: rest, Q, e =>
      sarsaLambdaEpisode α decay rest
        (fun p => Q p + α * (r + sarsaLambdaNext Q rest - Q (s, a)) *
          Function.update e (s, a) (e (s, a) + 1) p)
        (fun p => decay * Function.update e (s, a) (e (s, a) + 1) p)

/-- **SARSA(λ) temporal-difference errors of an episode.** For a learning rate `α`, a trace decay
`λ`, the steps `(s_i, a_i, r_i)` of an episode, action values `Q` and eligibility traces `e`, the
list of the errors `δ_i = r_i + Q(s_{i+1}, a_{i+1}) - Q(s_i, a_i)` formed with the values current at
step `i`, as `sarsaLambdaEpisode` updates them, where `Q(s_{i+1}, a_{i+1})` is `0` after the last
step (`sarsaLambdaNext`).

Source: introduced here, for the reward prediction errors `δ_{i,t}` of W. Kool, F. A. Cushman and
S. J. Gershman, "When does model-based control pay off?", PLoS Computational Biology 12(8) (2016),
e1005090, Methods, "Computational model", which are stated there for the two stages of a trial of
the two-step task. -/
noncomputable def sarsaLambdaErrors (α decay : ℝ) :
    List (S × A × ℝ) → (S × A → ℝ) → (S × A → ℝ) → List ℝ
  | [], _, _ => []
  | (s, a, r) :: rest, Q, e =>
      (r + sarsaLambdaNext Q rest - Q (s, a)) ::
        sarsaLambdaErrors α decay rest
          (fun p => Q p + α * (r + sarsaLambdaNext Q rest - Q (s, a)) *
            Function.update e (s, a) (e (s, a) + 1) p)
          (fun p => decay * Function.update e (s, a) (e (s, a) + 1) p)

/-- **SARSA(λ) action values after a trial.** For a learning rate `α`, a trace decay `λ`, the
steps `(s_i, a_i, r_i)` of a trial and action values `Q`, the action values after the trial's
SARSA(λ) updates (`sarsaLambdaEpisode`) from eligibility traces equal to `0` at its start.

Source: introduced here, for the model-free learner of W. Kool, F. A. Cushman and S. J. Gershman,
"When does model-based control pay off?", PLoS Computational Biology 12(8) (2016), e1005090,
Methods, "Computational model", which is stated there with traces set to `0` at the beginning of
each trial of the two-step task. -/
noncomputable def sarsaLambdaTrial (α decay : ℝ) (steps : List (S × A × ℝ)) (Q : S × A → ℝ) :
    S × A → ℝ :=
  sarsaLambdaEpisode α decay steps Q 0

/-- **A two-step SARSA(λ) trial in closed form.** Let `α` and `λ` be real, let a trial visit the
pair `p₁ = (s₁, a₁)` with reward `r₁` and then a different pair `p₂ = (s₂, a₂)` with reward `r₂`,
and let `Q` be the action values before the trial. With `δ₁ = r₁ + Q(p₂) - Q(p₁)` and
`δ₂ = r₂ - Q(p₂)`, the trial (`sarsaLambdaTrial`) gives `Q(p₁) + α δ₁ + α λ δ₂` at `p₁`,
`Q(p₂) + α δ₂` at `p₂`, and `Q(p)` at every other pair `p`.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".

Source's version: in a trial of the two-step task, where `r₁ = 0`, both the first- and the
second-stage values are updated at the second stage, the first-stage values receiving a prediction
error down-weighted by `λ`. -/
theorem sarsaLambdaTrial_pair (α decay : ℝ) {s₁ s₂ : S} {a₁ a₂ : A} (h : (s₁, a₁) ≠ (s₂, a₂))
    (r₁ r₂ : ℝ) (Q : S × A → ℝ) :
    sarsaLambdaTrial α decay [(s₁, a₁, r₁), (s₂, a₂, r₂)] Q = fun p =>
      if p = (s₁, a₁) then
        Q (s₁, a₁) + α * (r₁ + Q (s₂, a₂) - Q (s₁, a₁)) + α * decay * (r₂ - Q (s₂, a₂))
      else if p = (s₂, a₂) then Q (s₂, a₂) + α * (r₂ - Q (s₂, a₂))
      else Q p := by
  funext p
  have h' : (s₂, a₂) ≠ (s₁, a₁) := Ne.symm h
  simp only [sarsaLambdaTrial, sarsaLambdaEpisode, Pi.zero_apply, zero_add]
  by_cases hp₁ : p = (s₁, a₁)
  · subst hp₁
    simp [Function.update_apply, h, h']
    ring
  · by_cases hp₂ : p = (s₂, a₂)
    · subst hp₂
      simp [Function.update_apply, h']
    · simp [Function.update_apply, hp₁, hp₂]

/-- **The errors of a two-step SARSA(λ) trial.** Let `α` and `λ` be real, let a trial visit the
pair `p₁ = (s₁, a₁)` with reward `r₁` and then a different pair `p₂ = (s₂, a₂)` with reward `r₂`,
and let `Q` be the action values before the trial. Then the temporal-difference errors of the trial
(`sarsaLambdaErrors`, from traces equal to `0`) are `δ₁ = r₁ + Q(p₂) - Q(p₁)` and
`δ₂ = r₂ - Q(p₂)`.

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".

Source's version: in a trial of the two-step task, where `r₁ = 0`, the errors are
`δ₁ = Q(s₂, a₂) - Q(s₁, a₁)` and `δ₂ = r₂ - Q(s₂, a₂)`. -/
theorem sarsaLambdaErrors_pair (α decay : ℝ) {s₁ s₂ : S} {a₁ a₂ : A} (h : (s₁, a₁) ≠ (s₂, a₂))
    (r₁ r₂ : ℝ) (Q : S × A → ℝ) :
    sarsaLambdaErrors α decay [(s₁, a₁, r₁), (s₂, a₂, r₂)] Q 0 =
      [r₁ + Q (s₂, a₂) - Q (s₁, a₁), r₂ - Q (s₂, a₂)] := by
  have h' : (s₂, a₂) ≠ (s₁, a₁) := Ne.symm h
  simp [sarsaLambdaErrors, h']

/-- **Without trace decay each step updates its own pair only.** Let `α` be real, let `Q` be
action values and `(s, a, r)` the first step of an episode with further steps `rest`. With trace
decay `λ = 0` and traces equal to `0`, the episode's SARSA(λ) updates (`sarsaLambdaEpisode`) are
those of the episode `rest` from the values `Q` with `Q(s, a)` replaced by `Q(s, a) + α δ`, where
`δ = r + Q(s', a') - Q(s, a)` for the next pair `(s', a')`, or `δ = r - Q(s, a)` when the step is
the last (`sarsaLambdaNext`).

Source: W. Kool, F. A. Cushman and S. J. Gershman, "When does model-based control pay off?", PLoS
Computational Biology 12(8) (2016), e1005090, Methods, "Computational model".

Source's version: in a trial of the two-step task, when `λ = 0` only the values of the current
state get updated. -/
theorem sarsaLambdaEpisode_cons_zero (α : ℝ) (s : S) (a : A) (r : ℝ)
    (rest : List (S × A × ℝ)) (Q : S × A → ℝ) :
    sarsaLambdaEpisode α 0 ((s, a, r) :: rest) Q 0 =
      sarsaLambdaEpisode α 0 rest
        (Function.update Q (s, a) (Q (s, a) + α * (r + sarsaLambdaNext Q rest - Q (s, a)))) 0 := by
  simp only [sarsaLambdaEpisode]
  congr 1
  · funext p
    by_cases hp : p = (s, a)
    · subst hp
      simp
    · simp [hp]
  · funext p
    simp

end Cslib.MachineLearning.SarsaLambda
