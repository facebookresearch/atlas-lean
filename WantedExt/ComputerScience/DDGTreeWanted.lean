/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum

/-!
# Discrete distribution generating tree semantics
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Cslib.Algorithms.Lean.Sampling

/-- Evaluate a finite binary prefix in chronological order, including the empty prefix. -/
def ddgEvalPrefix {α : Type*} (T : List Bool → Option α) (n : ℕ)
    (bits : ℕ → Bool) : Option α :=
  T (List.ofFn fun i : Fin n => bits i)

/-- Data and laws for running a binary tree on independent coin flips. All probabilities and
expectations are unconditional, and may include nonterminating runs. -/
structure DDGTreeSemantics {α : Type*} [Countable α] (T : List Bool → Option α) where
  stopTime : (ℕ → Bool) → ℕ∞
  output : (ℕ → Bool) → Option α
  coinStream : unitInterval → Measure (ℕ → Bool)
  prefixMass : unitInterval → ℕ → Option α → ℝ≥0∞
  outputMass : unitInterval → α → ℝ≥0∞
  Generates : unitInterval → PMF α → Prop
  expectedCost : unitInterval → (ℕ → ℝ≥0) → ℝ≥0∞
  expectedFlips : unitInterval → ℝ≥0∞
  stopTime_eq_nat : ∀ bits (n : ℕ), stopTime bits = (n : ℕ∞) ↔
    ddgEvalPrefix T n bits ≠ none ∧ ∀ k : ℕ, k < n → ddgEvalPrefix T k bits = none
  stopTime_eq_top : ∀ bits, stopTime bits = ⊤ ↔
    ∀ n, ddgEvalPrefix T n bits = none
  stopTime_tail : ∀ bits (n : ℕ), (n : ℕ∞) < stopTime bits ↔ ddgEvalPrefix T n bits = none
  output_spec : ∀ bits a, output bits = some a ↔
    ∃ n : ℕ, stopTime bits = (n : ℕ∞) ∧ ddgEvalPrefix T n bits = some a
  coinStream_spec : ∀ ρ, coinStream ρ =
    Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false ρ)
  coinStream_half : coinStream ⟨1 / 2, by constructor <;> norm_num⟩ =
    Measure.infinitePi (fun _ : ℕ => (PMF.uniformFintype Bool).toMeasure)
  measurable_prefix : ∀ n r, MeasurableSet {bits | ddgEvalPrefix T n bits = r}
  measurable_output : ∀ a, MeasurableSet {bits | stopTime bits < ⊤ ∧ output bits = some a}
  prefixMass_spec : ∀ ρ n r, prefixMass ρ n r =
    coinStream ρ {bits | ddgEvalPrefix T n bits = r}
  outputMass_spec : ∀ ρ a, outputMass ρ a =
    coinStream ρ {bits | stopTime bits < ⊤ ∧ output bits = some a}
  outputMass_limit : ∀ ρ a, Filter.Tendsto (fun n => prefixMass ρ n (some a))
    Filter.atTop (𝓝 (outputMass ρ a))
  generates_spec : ∀ ρ p, Generates ρ p ↔ ∀ a, outputMass ρ a = p a
  expectedCost_integral : ∀ ρ w, expectedCost ρ w = ∫⁻ bits,
    ∑' n : ℕ, ({b | (n : ℕ∞) < stopTime b} : Set (ℕ → Bool)).indicator
      (fun _ => (w n : ℝ≥0∞)) bits ∂coinStream ρ
  expectedCost_tail : ∀ ρ w, expectedCost ρ w =
    ∑' n : ℕ, (w n : ℝ≥0∞) * coinStream ρ {bits | (n : ℕ∞) < stopTime bits}
  expectedFlips_unit : ∀ ρ, expectedFlips ρ = expectedCost ρ (fun _ => 1)
  expectedFlips_integral : ∀ ρ, expectedFlips ρ =
    ∫⁻ bits, (stopTime bits : ℝ≥0∞) ∂coinStream ρ
  expectedFlips_tail : ∀ ρ, expectedFlips ρ =
    ∑' n : ℕ, coinStream ρ {bits | (n : ℕ∞) < stopTime bits}

/-- **Discrete distribution generating (DDG) tree semantics.** Let `α` be countable and let
`T` map finite binary strings to `Option α`, with `none` denoting an internal node. Assume
that an outcome persists under every extension. Equip `T` with its semantics under independent
bits whose probability of `true` is any `ρ ∈ [0, 1]`, including the fair uniform-bit instance.

The stopping time is the least successful prefix length, or infinity; the empty prefix is
included. The output is the label at that stopping prefix. Its unconditioned mass is the
probability of finite termination with that label, and is the limit of finite-prefix masses.
Generation of `p : PMF α` means pointwise equality of these masses with `p`. For nonnegative
weights `w n`, charged when flip `n + 1` is read, expected cost is both the expectation of
incurred charges and the weighted survival sum. Unit costs give the expectation of the
stopping time and the unweighted survival sum, allowing infinite expectations.

Sources: Donald E. Knuth and Andrew C. Yao, *The Complexity of Nonuniform Random Number
Generation*, in *Algorithms and Complexity: New Directions and Recent Results*, Academic
Press, 1976, pp. 357–428; Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*,
2nd ed., Wiley-Interscience, 2006, §5.11, p. 135 and Fig. 5.7. The biased-bit and weighted-cost
semantics include the fair-bit, unit-cost model. -/
def_wanted ddgTreeSemantics {α : Type*} [Countable α] (T : List Bool → Option α)
    (hT : ∀ w u a, T w = some a → T (w ++ u) = some a) : DDGTreeSemantics T

end Cslib.Algorithms.Lean.Sampling

end
