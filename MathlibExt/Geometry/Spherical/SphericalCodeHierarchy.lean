/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_SphericalCodes.lean`, lines 236–237 and 250 (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portion: `interlacedRate`, which packages `closedHierarchyVariationalRate` (lines 236–237)
and `levelRate` (line 250).
-/

module

public import MathlibExt.Geometry.Spherical.SphericalCodeObjectives

/-!
# Interlaced variational objectives for spherical codes

A natural-number level gives the strict variational infimum at that level. The top index
instead gives the weakly feasible infimum over all levels, with interlacing still strict.
For any real cutoff $s<1$ both kinds of infimum are of nonempty sets bounded below by zero.
These are variational objectives, not assertions about an asymptotic code rate.

## References

* OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, §1.2,
  pp. 30–31 (equation (9), objective formulas and Theorem 1.2, for the two feasibility constraints).
  <https://cdn.openai.com/pdf/ten-proofs-oai.pdf>
* OpenAI, `ten-proofs`, `ComparatorChallenges/B_SphericalCodes.lean`, `HigherHierarchy`,
  `closedHierarchyVariationalRate` (lines 232–237) and `levelRate` (lines 246–250), with
  objective formulas on lines 192–224 and `sphericalEntropy` on lines 28–29.
  <https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L190-L250>
-/

@[expose] public section

namespace MathlibExt.Geometry.SphericalCodeHierarchy

/-- **Interlaced variational objectives for spherical codes.** For a real cutoff $s$ and a
finite index $r$, `interlacedRate r s` is the infimum of $\Phi(a,b)$ over level-$r$ arrays
$a_0>b_0>a_1>\cdots>b_{r-1}>a_r\ge 0$ with $s<2\Gamma(a,b)$. At index $\top$ it is the
closed hierarchy rate: the infimum over all natural-number levels with $s\le 2\Gamma(a,b)$,
still requiring strict interlacing. At level zero only $a_0\ge 0$ is required for interlacing.

With $q(u)=u(1+u)$, the weight at $\ell$ is
$w_\ell=\prod_{j<r}(q(a_\ell)-q(b_j))/\prod_{j\ne\ell}(q(a_\ell)-q(a_j))$, where the
denominator ranges over $j\le r$ other than $\ell$. Empty products are one. The spectral objective
is $\Gamma(a,b)=\sum_{\ell\le r} w_\ell\sqrt{q(a_\ell)}/(1+2a_\ell)$, and the entropy
objective is $\Phi(a,b)=\sum_{\ell\le r}h_S(a_\ell)-\sum_{j<r}h_S(b_j)$, with
$h_S(u)=(1+u)\log_2(1+u)-u\log_2(u)$ and the logarithmic product at zero taken as zero.

The infima are real `sInf`, with value zero for an empty feasible set.
`Interlacing.weight_denominator_ne_zero` proves that the weight denominators do not vanish
on interlacing arrays. `levelObjectives_nonempty` and `closedObjectives_nonempty` prove
feasibility for $s<1$. `zero_mem_lowerBounds_levelObjectives` and
`zero_mem_lowerBounds_closedObjectives` prove that zero is a lower bound for any cutoff.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2,
§1.2, equation (9) and Theorem 1.2 (pp. 30–31); strict fixed-level and weak all-level infima
follow the pinned `B_SphericalCodes.lean`, `HigherHierarchy`, lines 190–237 and 246–250.
https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_SphericalCodes.lean#L190-L250 -/
noncomputable def interlacedRate (level : WithTop ℕ) (s : ℝ) : ℝ :=
  WithTop.recTopCoe (sInf (closedObjectives s)) (fun r ↦ sInf (levelObjectives r s)) level

/-- **The level rate is a greatest lower bound.** For $s<1$ and a natural-number index $r$,
`interlacedRate r s` is the greatest lower bound of the strict level-$r$ objective set. -/
lemma isGLB_interlacedRate_of_nat (r : ℕ) {s : ℝ} (hs : s < 1) :
    IsGLB (levelObjectives r s) (interlacedRate r s) :=
  isGLB_csInf (levelObjectives_nonempty r hs) ⟨0, zero_mem_lowerBounds_levelObjectives r s⟩

/-- **The closed rate is a greatest lower bound.** For $s<1$, `interlacedRate ⊤ s` is the
greatest lower bound of the weak all-level objective set. -/
lemma isGLB_interlacedRate_top {s : ℝ} (hs : s < 1) :
    IsGLB (closedObjectives s) (interlacedRate ⊤ s) :=
  isGLB_csInf (closedObjectives_nonempty hs) ⟨0, zero_mem_lowerBounds_closedObjectives s⟩

end MathlibExt.Geometry.SphericalCodeHierarchy
