/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FinCases

/-!
# Learning the value of a compound cue

The elemental Rescorla–Wagner model updates the associative strength $V_i$ of each cue $i$ on a
trial by $\alpha_i \beta x_i \delta$, where $x_i$ is the cue's presence, $\alpha_i$ its salience,
$\beta$ the learning rate of the outcome, and $\delta = \lambda - \sum_j x_j V_j$ the prediction
error that all cues share, for an outcome of magnitude $\lambda$ (`predictionError`,
`simultaneousUpdate`).
`rescorlaWagner_update_properties` shows that an absent cue keeps its strength, that a zero
prediction error changes no strength, and that two present cues of strengths $(0, 0)$ and an
outcome of magnitude $1$ with $\alpha_i \beta = 1/4$ give $(1/4, 1/4)$, while strengths $(1, 0)$
stay unchanged: the first cue blocks learning about the second.

## Implementation notes

* The three properties are derived here, directly from the rule: the update of cue $i$ carries the
  factors $x_i$ and $\delta$, and in the two-cue example the prediction error is $1$ from
  $(0, 0)$ and $0$ from $(1, 0)$. The hypotheses that the presences are $0$ or $1$ and that the
  rates lie in $[0, 1]$ are the setting of the rule; the proof does not use them.

## References

* D. S. Touretzky, "The Rescorla-Wagner Learning Model", lecture 5.1, slides 8–10 and 14,
  https://www.cs.cmu.edu/afs/cs/academic/class/15883-f23/slides/conditioning-rw.pdf.
* R. A. Rescorla and A. R. Wagner, "A theory of Pavlovian conditioning: variations in the
  effectiveness of reinforcement and nonreinforcement", in Classical Conditioning II: Current
  Research and Theory (1972), pp. 64–99 (not read).
-/

@[expose] public section

namespace WantedExt.Biology.CompoundCueLearningWanted

open scoped BigOperators

/-- For finitely many cues with presences `x`, pretrial associative strengths `V` and outcome
magnitude `λ`, the shared prediction error `λ - ∑ⱼ xⱼ Vⱼ`. -/
noncomputable def predictionError {ι : Type*} [Fintype ι]
    (x V : ι → ℝ) (lam : ℝ) : ℝ :=
  lam - ∑ j, x j * V j

/-- The elemental Rescorla–Wagner simultaneous update `Vᵢ + αᵢ β xᵢ δ`, where
`δ = λ - ∑ⱼ xⱼ Vⱼ` is the shared prediction error, with cue salience `α` and outcome learning
rate `β`.

Touretzky (lecture 5.1, slide 9) writes the rule with "Xi = presence of CS i".

Source: D. S. Touretzky, "The Rescorla-Wagner Learning Model", lecture 5.1, slide 9,
https://www.cs.cmu.edu/afs/cs/academic/class/15883-f23/slides/conditioning-rw.pdf. -/
noncomputable def simultaneousUpdate {ι : Type*} [Fintype ι]
    (x V α : ι → ℝ) (β lam : ℝ) : ι → ℝ :=
  fun i => V i + α i * β * x i * predictionError x V lam

/-- **Learning the value of a compound cue.** For finitely many cues $i$, let $x_i \in \{0, 1\}$
indicate the presence of cue $i$, $V_i$ be its pretrial associative strength and
$\alpha_i \in [0, 1]$ its salience, and let $\lambda$ be the outcome magnitude and
$\beta \in [0, 1]$ the outcome learning rate. The simultaneous elemental Rescorla–Wagner update
$V_i + \alpha_i \beta x_i \delta$, with the shared prediction error
$\delta = \lambda - \sum_j x_j V_j$, leaves the strength of every absent cue unchanged and leaves
every strength unchanged when $\delta = 0$. The strengths $V_i$ and the magnitude $\lambda$ are
arbitrary real numbers.

For two present cues (indexed by $0$ and $1$), outcome magnitude $1$ and effective rates
$\alpha_i \beta = 1/4$, initial strengths $(0, 0)$ become $(1/4, 1/4)$, whereas $(1, 0)$ remain
unchanged. This blocking statement assumes zero error; it asserts no finite-pretraining
convergence.

The hypotheses that each $x_i$ is $0$ or $1$ and that the saliences and the learning rate lie in
$[0, 1]$, those of the two-cue example included, are kept as the setting of the rule; the
conclusions hold without them.

Source: derived here, from the Rescorla–Wagner learning rule as D. S. Touretzky states it in
"The Rescorla-Wagner Learning Model", lecture 5.1: slide 9 (the rule), slides 8 and 10 (the
model and its assumptions) and slide 14 (blocking, described there in words),
https://www.cs.cmu.edu/afs/cs/academic/class/15883-f23/slides/conditioning-rw.pdf.

Source: for the learning rule, introduced in R. A. Rescorla and A. R. Wagner, "A theory of
Pavlovian conditioning: variations in the effectiveness of reinforcement and nonreinforcement",
in Classical Conditioning II: Current Research and Theory (1972), pp. 64–99 (not read). -/
theorem rescorlaWagner_update_properties {ι : Type*} [Fintype ι]
    (x V α : ι → ℝ) (β lam : ℝ)
    (_hx : ∀ i, x i = 0 ∨ x i = 1)
    (_hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (_hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, x i = 0 → simultaneousUpdate x V α β lam i = V i) ∧
    (predictionError x V lam = 0 → simultaneousUpdate x V α β lam = V) ∧
    (∀ (α₂ : Fin 2 → ℝ) (β₂ : ℝ),
      (∀ i, α₂ i ∈ Set.Icc (0 : ℝ) 1) → β₂ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ i, α₂ i * β₂ = 1 / 4) →
      simultaneousUpdate (fun _ => 1) (fun _ => 0) α₂ β₂ 1 = (fun _ => 1 / 4) ∧
      simultaneousUpdate (fun _ => 1) (fun i => if i = 0 then 1 else 0) α₂ β₂ 1 =
        (fun i => if i = 0 then 1 else 0)) := by
  refine ⟨fun i hi => by simp [simultaneousUpdate, hi], fun h => funext fun i => by
    simp [simultaneousUpdate, h], fun α₂ β₂ _ _ h => ⟨funext fun i => ?_, funext fun i => ?_⟩⟩
  · simp [simultaneousUpdate, predictionError, h i]
  · fin_cases i <;> simp [simultaneousUpdate, predictionError]

end WantedExt.Biology.CompoundCueLearningWanted
