/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PACLearning.Occam
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Multiclass weak learnability relative to random guessing on lists

Brukhim, Daniely, Mansour and Moran's *better-than-random-guess* (BRG) condition, in CSLib's PAC
vocabulary. A *list function* `μ : X → Y^k` (`μ : X → Fin k → Y`) proposes `k` labels at every
point, and `y ∈ μ(x)` means that `y` is one of them (`μ x j = y` for some `j`).

* `IsBRG γ μ D h`: the hypothesis `h` satisfies the `γ`-BRG condition with respect to `μ` and the
  distribution `D` on `X × Y`: `Pr_D[h(x) = y] ≥ (1/k + γ) Pr_D[y ∈ μ(x)]`.
* `SatisfiesBRG γ H W`: the learning rule `W`, which receives labelled examples and a list
  function, satisfies the `γ`-BRG condition for the class `H`: for some sample size `m₀(δ)`, for
  every confidence `δ`, every `H`-realizable `D`, every `k ≥ 2` and every `μ : X → Y^k`, it outputs
  from `m₀(δ)` independent examples of `D` and `μ`, with probability at least `1 - δ`, a
  hypothesis satisfying the inequality above.
* `SatisfiesEmpiricalBRG γ δ S W`: the empirical version for a sample `S = ((x_i, y_i))_{i < m}`:
  for some `m₀`, for every distribution `p` on the indices, every `k ≥ 2` and every list function
  `μ` on the points of `S`, the rule outputs from `m₀` examples drawn from `S` according to `p`,
  with probability at least `1 - δ`, a hypothesis `h` with
  `∑ᵢ pᵢ 1[h(xᵢ) = yᵢ] ≥ (1/k + γ) ∑ᵢ pᵢ 1[yᵢ ∈ μ(xᵢ)]`.

## Implementation notes

The probability of failure is the product measure of the failure set, as in CSLib's
`IsPACLearnerFor`, and the confidence `δ` ranges over `(0, 1)`. Realizability is
`realizableFamily H`: some hypothesis of `H` has error `0`. In the empirical version the rule
receives a list function on the points `{x_i}` of `S` (a function on the subtype
`Set.range fun i => (S i).1`), and `m` examples drawn according to `p` have the law of `m`
independent copies of the image of `p` under `i ↦ (x_i, y_i)`.

## References

* N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive weak
  learning criteria*, NeurIPS 2023, arXiv:2307.00642v1, Definitions 1 and 2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.PACLearning

open MeasureTheory
open scoped ENNReal NNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **The `γ`-BRG condition for a hypothesis.** For a real number `γ`, a list function
`μ : X → Fin k → Y`, a measure `D` on `X × Y` and a hypothesis `h : X → Y`,

`Pr_D[h(x) = y] ≥ (1/k + γ) Pr_D[y ∈ μ(x)]`,

where `y ∈ μ(x)` means `μ x j = y` for some `j`, and `Pr_D` is the measure `D` of a set of pairs
`(x, y)`, as a real number (`Measure.real`).

Source: N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive
weak learning criteria*, arXiv:2307.00642v1 (2023), Definition 1, Equation (1), p. 3. -/
def IsBRG (γ : ℝ) {k : ℕ} (μ : X → Fin k → Y) (D : Measure (X × Y)) (h : X → Y) : Prop :=
  (1 / k + γ) * D.real {p : X × Y | ∃ j, μ p.1 j = p.2} ≤ D.real {p : X × Y | h p.1 = p.2}

/-- **The `γ`-BRG condition for a learning rule.** For a real number `γ` and a class
`H ⊆ (X → Y)`, a learning rule `W`, which maps a list function `μ : X → Fin k → Y` and a labelled
sample of size `m` to a hypothesis `W μ S : X → Y`, satisfies the condition if there is a sample
size `m₀(δ)` for every `δ ∈ (0, 1)` such that, for every `δ ∈ (0, 1)`, every probability measure
`D` on `X × Y` in `realizableFamily H`, every `k ≥ 2` and every list function
`μ : X → Fin k → Y`, the samples `S` of `m₀(δ)` independent examples of `D` for which `W μ S`
does not satisfy `IsBRG γ μ D` have probability at most `δ` under `D^{m₀(δ)}`.

Source: N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive
weak learning criteria*, arXiv:2307.00642v1 (2023), Definition 1, p. 3, which asks for the
inequality "with probability 1 − δ, when given m₀(δ) i.i.d. examples". -/
def SatisfiesBRG (γ : ℝ) (H : ConceptClass X Y)
    (W : ∀ {k m : ℕ}, (X → Fin k → Y) → LabeledSample X Y m → X → Y) : Prop :=
  ∃ m₀ : Set.Ioo (0 : ℝ≥0) 1 → ℕ, ∀ δ : Set.Ioo (0 : ℝ≥0) 1,
    ∀ (D : Measure (X × Y)) [IsProbabilityMeasure D], D ∈ realizableFamily H →
      ∀ k, 2 ≤ k → ∀ μ : X → Fin k → Y,
        Measure.pi (fun _ : Fin (m₀ δ) => D) {S : LabeledSample X Y (m₀ δ) | ¬ IsBRG γ μ D (W μ S)}
          ≤ δ.val

/-- **The empirical `γ`-BRG condition.** For a real number `γ`, a confidence `δ ∈ (0, 1)` and a
labelled sample `S = ((x_i, y_i))_{i < m}`, a learning rule `W`, which maps a list function
`μ` on the points `{x_i}` of `S` (a function on the subtype `Set.range fun i => (S i).1`) and a
labelled sample of size `m₀` to a hypothesis `W μ T : X → Y`, satisfies the condition for `S` if
there is an integer `m₀` such that for every distribution `p` on the indices `{0, …, m - 1}`
(`PMF (Fin m)`), every `k ≥ 2` and every such list function `μ` with `k` labels, the samples `T`
of `m₀` examples drawn independently from `S` according to `p` (the product of `m₀` copies of the
image of `p` under `i ↦ (x_i, y_i)`) for which `h = W μ T` does not satisfy

`∑_i p_i 1[h(x_i) = y_i] ≥ (1/k + γ) ∑_i p_i 1[y_i ∈ μ(x_i)]`

have probability at most `δ`, where `y_i ∈ μ(x_i)` means `μ x_i j = y_i` for some `j`.

Source: N. Brukhim, A. Daniely, Y. Mansour and S. Moran, *Multiclass boosting: simple and intuitive
weak learning criteria*, arXiv:2307.00642v1 (2023), Definition 2, Equation (2) and footnote 1,
p. 3; the confidence `δ`, which Definition 2 does not give, is added here. -/
def SatisfiesEmpiricalBRG (γ : ℝ) (δ : Set.Ioo (0 : ℝ≥0) 1) {m : ℕ} (S : LabeledSample X Y m)
    (W : ∀ {k m₀ : ℕ}, (Set.range (fun i => (S i).1) → Fin k → Y) → LabeledSample X Y m₀ →
      X → Y) : Prop :=
  ∃ m₀ : ℕ, ∀ p : PMF (Fin m), ∀ k, 2 ≤ k → ∀ μ : Set.range (fun i => (S i).1) → Fin k → Y,
    Measure.pi (fun _ : Fin m₀ => p.toMeasure.map S)
      {T : LabeledSample X Y m₀ |
        ¬ ((1 / k + γ) * ∑ i, (p i).toReal *
              {i : Fin m | ∃ j, μ ⟨(S i).1, i, rfl⟩ j = (S i).2}.indicator 1 i ≤
            ∑ i, (p i).toReal * {i : Fin m | W μ T (S i).1 = (S i).2}.indicator 1 i)} ≤ δ.val

end Cslib.MachineLearning.PACLearning
