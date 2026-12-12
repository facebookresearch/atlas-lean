/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_BinaryCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the Hamming and Johnson feasibility conditions and variational objectives.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace InformationTheory

noncomputable def binaryEntropyBits (t : ℝ) : ℝ :=
  Real.binEntropy t / Real.log 2

noncomputable def hammingVariationalRate (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ a b : ℝ,
    0 ≤ b ∧ b < a ∧ a ≤ 1 / 2 ∧
    1 - 2 * δ < 2 * (a - b) * (1 - a - b) / Real.sqrt (a * (1 - a)) ∧
    r = binaryEntropyBits a - binaryEntropyBits b}

noncomputable def johnsonVariationalRate (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ α β γ u : ℝ,
    let z := 1 - 2 * u
    let m := 1 - 2 * α
    let σ := 1 - 2 * β - 2 * γ
    let η := 1 - 2 * α + 2 * β - 2 * γ
    δ / 2 < α ∧ α < 1 / 2 ∧ 0 ≤ β ∧ β < α / 2 ∧
    0 ≤ γ ∧ γ < (1 - α) / 2 ∧ β + γ < u ∧
    u < α ∧ u < α - β + γ ∧ u < 1 - α + β - γ ∧
    1 - δ / (2 * α * (1 - α)) <
      (σ * η - m * z ^ 2) ^ 2 / (z ^ 2 * (1 - m ^ 2) * (1 - z ^ 2)) +
      ((z ^ 2 - η ^ 2) * (σ ^ 2 - z ^ 2)) /
        (z ^ 2 * (1 - m ^ 2) * Real.sqrt (1 - z ^ 2)) ∧
    r = 1 - binaryEntropyBits α + binaryEntropyBits u -
      α * binaryEntropyBits (β / α) - (1 - α) * binaryEntropyBits (γ / (1 - α))}

/-- **Hamming and Johnson variational rates.** With binary entropy in bits
`h(t) = Real.binEntropy t / Real.log 2` and `0 log₂ 0 = 0`, for `0 < δ < 1/2` define
`V_H(δ) = sInf {h(a) - h(b) | 0 ≤ b < a ≤ 1/2,
1 - 2δ < 2(a - b)(1 - a - b) / √(a(1 - a))}`.
Define `V_J(δ)` as the real `sInf` of
`1 - h(α) + h(u) - α h(β/α) - (1 - α) h(γ/(1 - α))` over real `α, β, γ, u` with
`δ/2 < α < 1/2`, `0 ≤ β < α/2`, `0 ≤ γ < (1 - α)/2`, and
`β + γ < u < min(α, α - β + γ, 1 - α + β - γ)`.
Writing `z = 1 - 2u`, `m = 1 - 2α`, `σ = 1 - 2β - 2γ`, `η = 1 - 2α + 2β - 2γ`,
also require the strict inequality
`1 - δ/(2α(1 - α)) < (ση - mz²)²/(z²(1 - m²)(1 - z²)) +
((z² - η²)(σ² - z²))/(z²(1 - m²)√(1 - z²))`.
The requested value `V` satisfies `V = min (V_H δ) (V_J δ)`.
The formulas use Mathlib's total real operations and real `sInf` convention.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 55–152](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L55-L152). -/
def_wanted hammingJohnsonVariationalRate (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    {V : ℝ // V = min (hammingVariationalRate δ) (johnsonVariationalRate δ)}

end InformationTheory
