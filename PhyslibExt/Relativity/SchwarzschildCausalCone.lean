/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-!
# No outward crossing of the Schwarzschild gravitational radius

A future causal segment in the vacuum portion of a collapsing star's spacetime cannot
move from the gravitational radius into the region outside it.

## i. Overview

In ingoing Painlevé–Gullstrand coordinates, time is regular at the gravitational radius.
Write the positive areal radius as `r(t)` and normalize the future tangent by `dt = 1`.
In geometric units the metric gives the causal-cone inequality
`(r' + √(2M/r))² + v² ≤ 1`, where `v` is the magnitude of the angular part of the
spatial velocity, including the areal-radius factor. The inequality constrains the tangent,
not the future values of the radius. A differential inequality propagates the initial bound
along the segment, including for nonradial motion and initial equality.

## ii. Key results

`no_outward_crossing` applies on every finite interval of a differentiable causal segment
that stays in positive-radius Schwarzschild vacuum. It does not identify the event horizon
inside the dust or assume a Schwarzschild time coordinate there.

## iii. Table of contents

- A. A bound from the causal cone
- B. Propagation along a segment

## iv. References

J. R. Oppenheimer and H. Snyder, “On Continued Gravitational Contraction”,
*Physical Review* **56** (1939), 455–459, Sections I–II (isolation of the surface).
https://doi.org/10.1103/PhysRev.56.455

Y. Kanai, M. Siino and A. Hosoya, “Gravitational collapse in Painlevé–Gullstrand coordinates”,
*Progress of Theoretical Physics* **125** (2011), 1053–1065, Eq. (12) (the regular vacuum
metric) and Section III C (the causal structure of dust collapse). https://arxiv.org/abs/1008.0470
-/

namespace Schwarzschild

open Set

/-! ## A. A bound from the causal cone -/

private lemma cone_bound {M r w v : ℝ} (hM : 0 < M) (hr : 0 < r)
    (hc : (w + Real.sqrt (2 * M / r)) ^ 2 + v ^ 2 ≤ 1) :
    w ≤ (r - 2 * M) / (4 * M) := by
  let s := Real.sqrt (2 * M / r)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * M / r := Real.sq_sqrt (by positivity)
  have halg : s ^ 2 * r = 2 * M := (eq_div_iff hr.ne').mp hsq
  change (w + s) ^ 2 + v ^ 2 ≤ 1 at hc
  have h1 : w + s ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (w + s - 1)]
  have haux : 0 ≤ r * ((s - 1) ^ 2 * (2 * s + 1)) := by positivity
  apply (le_div_iff₀ (by positivity : 0 < 4 * M)).mpr
  calc
    w * (4 * M) ≤ (1 - s) * (4 * M) := by gcongr; linarith
    _ ≤ r - 2 * M := by nlinarith [congrArg (fun z : ℝ => z * s) halg]

/-! ## B. Propagation along a segment -/

/-- **No outward crossing of the Schwarzschild gravitational radius.**

In geometric units `G = c = 1`, the Schwarzschild vacuum metric of mass `M > 0` in ingoing
Painlevé–Gullstrand coordinates is `ds² = -dt² + (dr + √(2M/r) dt)² + r² dΩ²`.
With the future tangent normalized by `dt = 1`, the radial velocity is `w = dr/dt` and the
transverse speed is `v = r √((dθ/dt)² + sin²(θ) (dφ/dt)²)`.
The tangent is causal exactly when `(w + √(2M/r))² + v² ≤ 1`.

Let `a ≤ b` and `r` be continuous on `[a, b]`. Suppose that on `(a, b)` the radius is positive,
its derivative is `w(t)`, and the causal inequality holds at each time with transverse speed
`v(t)`. Then `r(a) ≤ 2M` implies `r(b) ≤ 2M`: the segment cannot cross outward.

Source: Y. Kanai, M. Siino and A. Hosoya, “Gravitational collapse in Painlevé–Gullstrand
coordinates” (2011), Eq. (12), https://arxiv.org/abs/1008.0470. -/
public theorem no_outward_crossing {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b)
    {r w v : ℝ → ℝ} (hcont : ContinuousOn r (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt r (w t) t)
    (hr : ∀ t ∈ Ioo a b, 0 < r t)
    (hcone : ∀ t ∈ Ioo a b, (w t + Real.sqrt (2 * M / r t)) ^ 2 + v t ^ 2 ≤ 1)
    (hstart : r a ≤ 2 * M) : r b ≤ 2 * M := by
  let k := (4 * M)⁻¹
  let F := fun t => Real.exp (-k * t) * (r t - 2 * M)
  have hf : ContinuousOn F (Icc a b) := by
    exact (continuous_const.mul continuous_id).rexp.continuousOn.mul
      (hcont.sub continuousOn_const)
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      Real.exp (-k * t) * (-k) * (r t - 2*M) + Real.exp (-k * t) * w t) (convex_Icc a b) hf
    · intro t ht
      rw [interior_Icc] at ht
      have he := (((hasDerivAt_id t).const_mul (-k)).exp).mul ((hd t ht).sub_const (2*M))
      simpa [F, Pi.mul_def] using he.hasDerivWithinAt (s := interior (Icc a b))
    · intro t ht
      rw [interior_Icc] at ht
      have hb := cone_bound hM (hr t ht) (hc := hcone t ht)
      have hg : w t - k * (r t - 2 * M) ≤ 0 := by
        simpa [sub_nonpos, k, div_eq_mul_inv, mul_comm] using hb
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-k * t)).le hg]
  have hba := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hnonpos : F a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hstart)
  have hlast : Real.exp (-k * b) * (r b - 2*M) ≤ 0 := hba.trans hnonpos
  by_contra! hout
  exact (not_lt_of_ge hlast) (mul_pos (Real.exp_pos _) (sub_pos.mpr hout))

end Schwarzschild
