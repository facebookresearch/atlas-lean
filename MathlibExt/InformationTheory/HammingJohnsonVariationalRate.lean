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
Adapted portions: the Hamming and Johnson feasibility conditions and variational objectives,
and their minimum.
-/

module

public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Hamming and Johnson variational rates

This file defines the binary entropy in bits, the Hamming and Johnson variational rates of a
real distance $\delta$, and their minimum, the combined variational rate.

## Main definitions

* `InformationTheory.hammingVariationalRate` and `InformationTheory.johnsonVariationalRate`: the
  two variational rates.
* `InformationTheory.combinedVariationalRate`: their minimum, for every real $\delta$.
* `InformationTheory.hammingJohnsonVariationalRate`: that minimum, with its defining condition.

## Implementation notes

The declarations keep the namespace `InformationTheory`, so their full names match the wanted
statement's page. `hammingJohnsonVariationalRate` keeps the two hypotheses $0 < \delta < 1/2$ of
its statement. Its value is `combinedVariationalRate`, which needs neither.

## References

* [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Lean
  formalization][openai2026tenproofs]
-/

@[expose] public section

namespace InformationTheory

/-- **Binary entropy in bits.** For real $t$, $h(t) = -t \log_2 t - (1 - t) \log_2 (1 - t)$,
computed as Mathlib's binary entropy divided by $\log 2$. Mathlib's total logarithm gives
$h(0) = h(1) = 0$ and defines $h$ at every real $t$.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 25–27](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L25-L27). -/
noncomputable def binaryEntropyBits (t : ℝ) : ℝ :=
  Real.binEntropy t / Real.log 2

/-- **Hamming variational rate.** For real $\delta$, $V_H(\delta)$ is the real infimum of
$h(a) - h(b)$ over real $a, b$ with $0 \le b < a \le 1/2$ and

$$1 - 2\delta < \frac{2(a - b)(1 - a - b)}{\sqrt{a(1 - a)}},$$

where $h$ is the binary entropy in bits. Square roots and quotients are Mathlib's total
operations, and a real infimum is $0$ for an empty set or one not bounded below.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 29–31 and 55–63](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L29-L63). -/
noncomputable def hammingVariationalRate (δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ a b : ℝ,
    0 ≤ b ∧ b < a ∧ a ≤ 1 / 2 ∧
    1 - 2 * δ < 2 * (a - b) * (1 - a - b) / Real.sqrt (a * (1 - a)) ∧
    r = binaryEntropyBits a - binaryEntropyBits b}

/-- **Johnson variational rate.** For real $\delta$, $V_J(\delta)$ is the real infimum of

$$1 - h(\alpha) + h(u) - \alpha\, h(\beta/\alpha) - (1 - \alpha)\, h\big(\gamma/(1 - \alpha)\big)$$

over real $\alpha, \beta, \gamma, u$ with $\delta/2 < \alpha < 1/2$, $0 \le \beta < \alpha/2$,
$0 \le \gamma < (1 - \alpha)/2$ and
$\beta + \gamma < u < \min(\alpha, \alpha - \beta + \gamma, 1 - \alpha + \beta - \gamma)$
such that, with $z = 1 - 2u$, $m = 1 - 2\alpha$, $\sigma = 1 - 2\beta - 2\gamma$ and
$\eta = 1 - 2\alpha + 2\beta - 2\gamma$,

$$1 - \frac{\delta}{2\alpha(1 - \alpha)} <
\frac{(\sigma\eta - m z^2)^2}{z^2(1 - m^2)(1 - z^2)} +
\frac{(z^2 - \eta^2)(\sigma^2 - z^2)}{z^2(1 - m^2)\sqrt{1 - z^2}}.$$

Here $h$ is the binary entropy in bits, the operations are Mathlib's total ones, and a real
infimum is $0$ for an empty set or one not bounded below. For $0 < \delta < 1/2$ this is the
source's Johnson rate, whose conditions also require $0 < \delta < 1/2$.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 94–149](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L94-L149). -/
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

/-- **Combined variational rate.** For real $\delta$,
$V(\delta) = \min(V_H(\delta), V_J(\delta))$ is the smaller of the Hamming variational rate
$V_H(\delta)$ and the Johnson variational rate $V_J(\delta)$. No condition is imposed on $\delta$.
For $0 < \delta < 1/2$ this is the source's combined variational rate, whose Johnson conditions
also require $0 < \delta < 1/2$.

Source: [OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Lean
formalization (`ComparatorChallenges/B_BinaryCodes.lean`, lines 151–152)][openai2026tenproofs]. -/
noncomputable def combinedVariationalRate (δ : ℝ) : ℝ :=
  min (hammingVariationalRate δ) (johnsonVariationalRate δ)

-- The value is `combinedVariationalRate`, which needs neither hypothesis on `δ`.
set_option linter.unusedVariables false in
/-- **Hamming and Johnson variational rates.** For $0 < \delta < 1/2$, the requested value is
$V(\delta) = \min\big(V_H(\delta), V_J(\delta)\big)$, the smaller of the Hamming variational rate
$V_H$ and the Johnson variational rate $V_J$ defined in this module.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 25–31 and 55–152](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L25-L152). -/
@[nolint unusedArguments]
noncomputable def hammingJohnsonVariationalRate (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    {V : ℝ // V = min (hammingVariationalRate δ) (johnsonVariationalRate δ)} :=
  ⟨combinedVariationalRate δ, rfl⟩

end InformationTheory
