/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_SphericalCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portion: the normalized logarithmic limsup, generalized to arbitrary size sequences.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.LiminfLimsup

/-!
# Logarithmic cardinality rates

The base-two logarithmic rate of a sequence of sizes is the real limsup of the logarithm of the
size divided by the index. When sizes are eventually positive and the normalized logarithms are
eventually bounded above, it is the ordinary upper exponential growth rate. With Mathlib's
totalized real logarithm, a size of `0` contributes the same normalized logarithm as a size of
`1`. If the normalized logarithms have no eventual real upper bound, the real `limsup` is `0`.

## References

* OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `sphericalCodeRate`
  (lines 239–244), for the specialization to spherical code sizes.
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244>
-/

@[expose] public section

open Filter

namespace MathlibExt.Asymptotics

/-- **Logarithmic cardinality rate.** For a natural-number size sequence $a$, take the real
limsup of $\log_2(a_n)/n$ as $n\to\infty$. Mathlib's total logarithm and division make the
term zero at both $a_n=0$ and $n=0$. No boundedness of the sequence of normalized logarithms
is assumed by the definition; if they have no eventual real upper bound (for example
$a_n=2^{n^2}$), the real `limsup` falls back to $0$ rather than $+\infty$.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science* (updated August 6,
2026), a preprint, Chapter 2, Section 1 (p. 28), where the rate $R_{\rm sph}(s)$ of spherical
codes is this limsup for the largest code sizes $A(n,s)$.
https://cdn.openai.com/pdf/ten-proofs-oai.pdf

Source: Claimed statement: `MetricCodes.Spherical.HigherHierarchy.sphericalCodeRate`, in OpenAI's
formal development `openai/ten-proofs` at `94bc0feb`, `ComparatorChallenges/B_SphericalCodes.lean`,
lines 239–244, with the spherical code sizes replaced by a general sequence.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244 -/
noncomputable def logCardinalityRate (a : ℕ → ℕ) : ℝ :=
  limsup (fun n : ℕ ↦ Real.logb 2 (a n : ℝ) / (n : ℝ)) atTop

/-- **Rate from matching upper and frequent lower bounds.** If the normalized logarithms of
$a$ are eventually at most $r$ and are at least $r$ at arbitrarily large indices, then the
logarithmic cardinality rate of $a$ equals $r$. -/
lemma logCardinalityRate_eq_of_eventually_le_of_frequently_ge {a : ℕ → ℕ} {r : ℝ}
    (hupper : ∀ᶠ n in atTop, Real.logb 2 (a n : ℝ) / (n : ℝ) ≤ r)
    (hlower : ∃ᶠ n in atTop, r ≤ Real.logb 2 (a n : ℝ) / (n : ℝ)) :
    logCardinalityRate a = r := by
  have hco : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.logb 2 (a n : ℝ) / (n : ℝ)) := by
    refine ⟨r, fun b hb ↦ ?_⟩
    obtain ⟨n, hn, hnb⟩ := (hlower.and_eventually (eventually_map.mp hb)).exists
    exact hn.trans hnb
  exact le_antisymm (limsup_le_of_le hco hupper) (le_limsup_of_frequently_le hlower ⟨r, hupper⟩)

/-- **Rate with no eventual upper bound.** If the normalized base-two logarithms of a size
sequence have no eventual real upper bound, its real logarithmic rate falls back to zero. -/
lemma logCardinalityRate_eq_zero_of_no_eventual_upper_bound {a : ℕ → ℕ}
    (h : ¬ ∃ b : ℝ, ∀ᶠ n in atTop, Real.logb 2 (a n : ℝ) / (n : ℝ) ≤ b) :
    logCardinalityRate a = 0 := by
  rw [logCardinalityRate, limsup_eq]
  have hempty : {b : ℝ | ∀ᶠ n in atTop, Real.logb 2 (a n : ℝ) / (n : ℝ) ≤ b} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ h ⟨b, hb⟩
  rw [hempty, Real.sInf_empty]

end MathlibExt.Asymptotics
