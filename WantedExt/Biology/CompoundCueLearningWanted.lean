/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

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

/-- **Learning the value of a compound cue.** For finitely many cues with binary presence
and salience and outcome learning-rate parameters in `[0, 1]`, the simultaneous elemental
Rescorla–Wagner update leaves absent cues unchanged and leaves every strength unchanged at
zero prediction error. Pretrial strengths and outcome magnitude are arbitrary real numbers.

For two present cues (indexed by `0` and `1`), outcome magnitude `1` and effective rates
`αᵢ β = 1/4`, initial strengths `(0, 0)` become `(1/4, 1/4)`, whereas `(1, 0)` remain
unchanged. This blocking statement assumes zero error; it asserts no finite-pretraining
convergence.

Sources: R. A. Rescorla and A. R. Wagner, "A theory of Pavlovian conditioning: variations
in the effectiveness of reinforcement and nonreinforcement", in Classical Conditioning II:
Current Research and Theory (1972), pp. 64–99; D. S. Touretzky, "The Rescorla-Wagner Learning
Model", lecture 5.1, slides 8–10 and 14,
https://www.cs.cmu.edu/afs/cs/academic/class/15883-f23/slides/conditioning-rw.pdf. -/
theorem_wanted rescorlaWagner_update_properties {ι : Type*} [Fintype ι]
    (x V α : ι → ℝ) (β lam : ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (∀ i, x i = 0 → simultaneousUpdate x V α β lam i = V i) ∧
    (predictionError x V lam = 0 → simultaneousUpdate x V α β lam = V) ∧
    (∀ (α₂ : Fin 2 → ℝ) (β₂ : ℝ),
      (∀ i, α₂ i ∈ Set.Icc (0 : ℝ) 1) → β₂ ∈ Set.Icc (0 : ℝ) 1 →
      (∀ i, α₂ i * β₂ = 1 / 4) →
      simultaneousUpdate (fun _ => 1) (fun _ => 0) α₂ β₂ 1 = (fun _ => 1 / 4) ∧
      simultaneousUpdate (fun _ => 1) (fun i => if i = 0 then 1 else 0) α₂ β₂ 1 =
        (fun i => if i = 0 then 1 else 0))

end WantedExt.Biology.CompoundCueLearningWanted
