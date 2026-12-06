/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Cslib.MachineLearning

/-- In outcome supervision, every token receives the advantage of its response. -/
def outcomeTokenAdvantage {Y : Type*} (length : Y → ℕ) (y : Y) (advantage : ℝ)
    (_t : Fin (length y)) : ℝ := advantage

/-- **Group-relative advantage.** For a prompt-indexed family of sampling probability laws
(which may be the current or an earlier policy), standardize a measurable, square-integrable
reward by its population mean and regularized deviation `sqrt (variance + ε)`, where `ε > 0`.
The sampled version uses an IID group of size `G ≥ 2`, its average reward, and its centered
empirical variance with divisor `G`. The scores below comprise the population score and the group
score parameterized by regularization; `outcomeTokenAdvantage` assigns the latter to response
tokens.

At zero regularization and positive empirical variance, the group score is `(reward - mean) / s`
and every token receives that response's score. No zero-variance masking convention is specified.
Using divisor `G - 1` changes the score by the ratio of regularized deviations, reducing to
`sqrt ((G - 1) / G)` at zero regularization and positive variance. The sources leave the empirical
variance divisor unspecified; this definition fixes `G` as the population variance's plug-in
counterpart. No measurable structure on prompts or on-policy restriction is imposed.

Sources: Y. Mroueh et al., *Revisiting Group Relative Policy Optimization: Insights into On-Policy
and Off-Policy Training*, ICLR 2026, §§2–3, equations (2), (7), and Remark 1;
Z. Shao et al., *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language
Models*, arXiv:2402.03300v3, §4.1.2; A. Fontana et al., *On the Hidden Objective Biases of
Group-based Reinforcement Learning*, ACL 2026, pp. 109–121, §3, equation (2), and Table 1. -/
public def_wanted groupRelativeAdvantage {X Y : Type*} [MeasurableSpace Y]
    (α : X → Measure Y) [∀ x, IsProbabilityMeasure (α x)] (r : X → Y → ℝ)
    (hr : ∀ x, Measurable (r x)) (hr₂ : ∀ x, MemLp (r x) 2 (α x))
    (ε : ℝ) (hε : 0 < ε) :
    { scores : (X → Y → ℝ) ×
        (∀ G : ℕ, X → (Fin G → Y) → ℝ → Fin G → ℝ) //
      (∀ x, variance (r x) (α x) =
        ∫ y, (r x y - ∫ z, r x z ∂α x) ^ 2 ∂α x) ∧
      (∀ x y, scores.1 x y =
        (r x y - ∫ z, r x z ∂α x) / Real.sqrt (variance (r x) (α x) + ε)) ∧
      (∀ (G : ℕ) (x : X), 2 ≤ G →
        iIndepFun (fun (i : Fin G) (ys : Fin G → Y) ↦ ys i)
          (Measure.pi fun _ : Fin G ↦ α x) ∧
        ∀ i : Fin G, MeasurePreserving (fun ys : Fin G → Y ↦ ys i)
          (Measure.pi fun _ : Fin G ↦ α x) (α x)) ∧
      (∀ (G : ℕ) (x : X) (ys : Fin G → Y), 2 ≤ G →
        let rewards := fun i ↦ r x (ys i)
        let mean := 𝔼 i, rewards i
        let v := 𝔼 i, (rewards i - mean) ^ 2
        let v' := (∑ i, (rewards i - mean) ^ 2) / ((G : ℝ) - 1)
        mean = (∑ i, rewards i) / (G : ℝ) ∧
        v = (∑ i, (rewards i - mean) ^ 2) / (G : ℝ) ∧
        (∀ (η : ℝ), 0 ≤ η → ∀ i : Fin G, (0 < η ∨ 0 < v) →
          scores.2 G x ys η i = (rewards i - mean) / Real.sqrt (v + η)) ∧
        (∀ i : Fin G, 0 < v →
          scores.2 G x ys 0 i = (rewards i - mean) / Real.sqrt v ∧
          ∀ (length : Y → ℕ) (t : Fin (length (ys i))),
            outcomeTokenAdvantage length (ys i) (scores.2 G x ys 0 i) t =
              (rewards i - mean) / Real.sqrt v) ∧
        (∀ i : Fin G,
          (rewards i - mean) / Real.sqrt (v' + ε) =
            Real.sqrt ((v + ε) / (v' + ε)) * scores.2 G x ys ε i) ∧
        (0 < v → ∀ i : Fin G,
          (rewards i - mean) / Real.sqrt v' =
            Real.sqrt (((G : ℝ) - 1) / (G : ℝ)) * scores.2 G x ys 0 i)) }

end Cslib.MachineLearning
