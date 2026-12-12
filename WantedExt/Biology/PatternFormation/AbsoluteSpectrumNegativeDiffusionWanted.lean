/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion

/-!
# Weighted stability and the minimal speed of negative-diffusion logistic fronts

The page's items 3–5 for the desingularised operator of
`Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion`: below the minimal speed
the waves are absolutely unstable in every one-sided weighted space, above it a weight moves
the whole essential spectrum into the open left half-plane, and at the minimal speed no weight
does, leaving the right edge at `0` (marginal stability).

These statements do not settle the full spectrum of the original singular operator; the
source leaves the interior-singularity contributions open (its Remark 3), and this module
does not state them.

## References

* Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in a
  negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
  1495–1522, <https://doi.org/10.1007/s00285-020-01547-1>, Section 3, equations (35)–(37).
-/

open Set

open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion
open Domains.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusion.Params

@[expose] public section

namespace WantedExt.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusionWanted

/-- **The weighted essential spectrum right edge.** For a one-sided weight `ν`, the real part
of the rightmost point of the essential spectrum of the `+∞`-state operator in the weighted
space `H¹_ν` is `λ − D_i ν² + ... `; here it is taken as the supremum of the real parts of the
two shifted parabolas `Λ_±(k − iν)`. Expressed on the leading edge, the weight `ν = c/(2 D_i)`
sends the right edge to `λ − c²/(4 D_i)`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *J. Math. Biol.* 81 (2020),
Section 3, equation (37). -/
noncomputable def weightedRightEdge (P : Params) (ν : ℝ) : ℝ :=
  max (P.lam - P.Di * (P.c / P.Di - ν) * ν) (-P.lam - P.Dg * (P.c / P.Dg - ν) * ν)

/-- **Absolute instability below the minimal speed** (item 3). For `c_β < c < c*` — here
rendered as `c < c*` in the admissible regime — the waves are absolutely unstable: in every
one-sided weighted space the essential spectrum still meets the open right half-plane, i.e.
for every weight `ν` the right edge is nonnegative.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, item 3. -/
theorem_wanted absolutelyUnstable_of_lt_minimalSpeed {P : Params} (hP : P.Admissible)
    (hc : 0 < P.c) (hlt : P.c < P.minimalSpeed) :
    ∀ ν : ℝ, 0 ≤ weightedRightEdge P ν

/-- **Weighted stability above the minimal speed** (item 4). For `c > c*` there is a weight —
the interval of equation (37) around `ν = c/(2 D_i)` — moving the whole essential spectrum
strictly into the open left half-plane; the weight `ν = c/(2 D_i)` moves the right edge
furthest, to `λ − c²/(4 D_i) < 0`, the right end of `σ⁺_abs`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, item 4. -/
theorem_wanted exists_weight_of_minimalSpeed_lt {P : Params} (hP : P.Admissible)
    (hc : P.minimalSpeed < P.c) :
    (∃ ν : ℝ, weightedRightEdge P ν < 0) ∧
      weightedRightEdge P (P.c / (2 * P.Di)) = P.lam - P.c ^ 2 / (4 * P.Di) ∧
      P.lam - P.c ^ 2 / (4 * P.Di) < 0

/-- **Marginal stability at the minimal speed** (item 5). At `c = c*` no weight moves the
essential spectrum into the open left half-plane — every weight leaves the right edge
nonnegative — and the best weight `ν = c*/(2 D_i)` leaves it exactly at `0`.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, "Travelling wave solutions in
a negative nonlinear diffusion–reaction model", *Journal of Mathematical Biology* 81 (2020),
1495–1522, https://doi.org/10.1007/s00285-020-01547-1, Section 3, item 5. -/
theorem_wanted marginal_at_minimalSpeed {P : Params} (hP : P.Admissible)
    (hc : P.c = P.minimalSpeed) :
    (∀ ν : ℝ, 0 ≤ weightedRightEdge P ν) ∧
      weightedRightEdge P (P.c / (2 * P.Di)) = 0

end WantedExt.Biology.PatternFormation.AbsoluteSpectrumNegativeDiffusionWanted
