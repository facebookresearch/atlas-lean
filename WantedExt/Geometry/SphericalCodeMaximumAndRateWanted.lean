/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

/-!
# Spherical code maximum and asymptotic rate

For dimension `n` and cutoff `s`, a spherical code is a finite set of unit vectors in `ℝⁿ`
whose distinct points have inner product at most `s`. `M(n, s)` is the supremum, in `ℕ∞`,
of the sizes of these sets, and the real rate `R(s)` is the limsup as `n → ∞` of
`n⁻¹ log₂ M(n, s)`, with `M` converted to a natural number before the logarithm. For
`0 < s < 1` the maximum is finite, and for `n > 0` it is positive. The kissing number is
the `s = 1 / 2` specialization. The code predicate, the cardinality supremum, and the rate
are the proved definitions in `MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate`;
this module pins the kissing-number construction and states the page's maximum-and-rate
claims as one wanted theorem over those definitions.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace NNReal Topology

open MathlibExt.Geometry.SphericalCode

namespace MathlibExt.Geometry.SphericalCodeMaximumAndRateWanted

/-- **Kissing number.** The kissing number in dimension `n`: the spherical code maximum at
cutoff `1 / 2`, the supremum in `ℕ∞` of the sizes of finite sets of unit vectors in `ℝⁿ`
whose distinct points have inner product at most `1 / 2`. At this cutoff a finite set is
admissible exactly when its points have norm one and distinct points are at distance at
least one, the kissing configuration of unit balls around a central ball.

Source: OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `kissingNumber`
(lines 162–163).
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L162-L163 -/
public noncomputable def kissingNumber (n : ℕ) : ℕ∞ :=
  sphericalCodeMaximum n (1 / 2)

/-- **Spherical code maximum and asymptotic rate.** For dimension `n` and cutoff `s`: a
finite set is a spherical code exactly when its points have norm one and distinct points
have inner product at most `s`; `M(n, s)` is the supremum in `ℕ∞` of the cardinalities of
the admissible sets; the real rate `R(s)` is the limsup over `n → ∞` of
`log₂(M(n, s).toNat) / n`; for `0 < s < 1` the maximum is finite and, when `0 < n`,
positive; and the kissing number equals the maximum at `s = 1 / 2`, is finite, is positive
when `0 < n`, and counts exactly the norm-one sets with pairwise distances at least one.

The `0 < s` side of the finiteness hypothesis is page-facing: the reused finiteness lemma
needs only `s < 1`. The `.toNat` conversion sends `⊤` to `0`, and the totalized logarithm
and division make the rate summand `0` at `M = 0` and at `n = 0`, as in the reused rate
definition.

Sources: OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `SphericalCode`
and `sphericalCodeNumber` (lines 151–163) and `sphericalCodeRate` (lines 239–244).
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L151-L163
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L239-L244 -/
public theorem_wanted sphericalCodeMaximumAndRateProperties :
    (∀ (n : ℕ) (s : ℝ) (C : Finset (EuclideanSpace ℝ (Fin n))),
      IsSphericalCode s C ↔
        (∀ x ∈ C, ‖x‖ = 1) ∧
          (C : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ ⟪x, y⟫_ℝ ≤ s))
    ∧ (∀ (n : ℕ) (s : ℝ),
        sphericalCodeMaximum n s =
          ⨆ C : { C : Finset (EuclideanSpace ℝ (Fin n)) // IsSphericalCode s C },
            (C.val.card : ℕ∞))
    ∧ (∀ (s : ℝ),
        sphericalCodeRate s =
          Filter.limsup
            (fun n : ℕ ↦ Real.logb 2 ((sphericalCodeMaximum n s).toNat : ℝ) / (n : ℝ))
            Filter.atTop)
    ∧ (∀ (n : ℕ) (s : ℝ),
        0 < s →
          s < 1 → sphericalCodeMaximum n s < ⊤ ∧ (0 < n → 0 < sphericalCodeMaximum n s))
    ∧ (∀ (n : ℕ), kissingNumber n = sphericalCodeMaximum n (1 / 2))
    ∧ (∀ (n : ℕ), kissingNumber n < ⊤)
    ∧ (∀ (n : ℕ), 0 < n → 0 < kissingNumber n)
    ∧ (∀ (n : ℕ) (C : Finset (EuclideanSpace ℝ (Fin n))),
        IsSphericalCode (1 / 2) C ↔
          (∀ x ∈ C, ‖x‖ = 1) ∧
            (C : Set (EuclideanSpace ℝ (Fin n))).Pairwise (fun x y ↦ 1 ≤ dist x y))

end MathlibExt.Geometry.SphericalCodeMaximumAndRateWanted
