/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

namespace Cslib.Algorithms.Lean.FloatingPoint

open MeasureTheory ProbabilityTheory

/-- **Probabilistic model of rounding errors.** Specify a predicate on families of exact operation
results `x` and relative rounding errors `δ` on a probability space. Each index denotes an operation
occurrence, and `x i ω` is its exact result on the given operands, before rounding. The errors are
measurable, mutually independent, and have mean zero; identical distributions are not required.
At every outcome, `fl p (x i ω) = x i ω * (1 + δ i ω)` and `|δ i ω| ≤ 2 ^ (-(p : ℤ))`.
The zero-result convention fixes `δ i ω = 0` when `x i ω = 0`; together with the rounding equation,
this makes every exact operation's error zero. Measurability and boundedness on a probability
space ensure that each mean is an integral of an integrable function.

Rounding uses the existing binary nearest-even model with unbounded exponents and positive
precision; its unit-roundoff bound is `abs_fl_sub_le`. Independence and centering are modeling
assumptions. Repeated operations on the same operands repeat their errors, and operands computed
earlier may introduce dependence. The predicate specifies which families satisfy the assumptions.

Source: Nicholas J. Higham and Theo Mary, *A New Approach to Probabilistic Rounding Error Analysis*,
SIAM J. Sci. Comput. 41(5) (2019), A2815–A2835, equation (1.2),
Section 2, Model 2.1 and its discussion.
<https://eprints.maths.manchester.ac.uk/2673/1/paper.pdf> -/
public def_wanted probabilisticRoundingModel (Ω ι : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℕ) (hp : 1 ≤ p) :
    {model : (ι → Ω → ℝ) → (ι → Ω → ℝ) → Prop //
      ∀ x δ, model x δ ↔
        (∀ i, Measurable (δ i)) ∧
        iIndepFun δ μ ∧
        (∀ i, ∫ ω, δ i ω ∂μ = 0) ∧
        ∀ i ω, fl p (x i ω) = x i ω * (1 + δ i ω) ∧
          |δ i ω| ≤ (2 : ℝ) ^ (-(p : ℤ)) ∧
          (x i ω = 0 → δ i ω = 0)}

end Cslib.Algorithms.Lean.FloatingPoint
