/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.OneStep
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.HullRaise

@[expose] public section

/-! # The intercept-raising hull (JQ §4.3, Case I.1, first bullet)

`hull r c` is the infimum of the affine functions `x ↦ αx + β` with `β ≥ c` that dominate `r` on
`[0, 1]` (the public `interceptHull`). Only the inequalities proved there are used; no minimality
among concave majorants is claimed. The source raises by a tangent line segment (Figure 6(a)).

For a Lemma-2-shaped curve `r` and `c > r(0)`:
* `concaveOn_hull`, `le_hull`, `hull_zero` (`= c`), `hull_le_add` (`≤ r + (c - r(0))`), so raises
  converge uniformly as `c ↓ r(0)`;
* `hull_eq_of_intercept_le` (locality): if the supporting line of `r` at `q₀` has intercept
  `r(q₀) - ∂₊r(q₀) q₀ ≥ c`, then `hull r c = r` on `[q₀, 1]`; the raise changes anonymous pricing
  only above the price `r(q₀)/q₀`.
* `supportIntercept_mono`: supporting-line intercepts are nondecreasing in the quantile. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ} {c : ℝ}

/- Affine majorants of `r` on `[0, 1]` with intercept at least `c` (the public
`RevenueCurveLaw.interceptMajorants`). -/
abbrev majorants (r : ℝ → ℝ) (c : ℝ) : Set (ℝ × ℝ) := interceptMajorants r c

/- The concave hull of `r` and the point `(0, c)` (the public `RevenueCurveLaw.interceptHull`). -/
noncomputable abbrev hull (r : ℝ → ℝ) (c : ℝ) (q : ℝ) : ℝ := interceptHull r c q

lemma majorants_nonempty (hc : ContinuousOn r (Icc 0 1)) (c : ℝ) : (majorants r c).Nonempty :=
  interceptMajorants_nonempty hc c

lemma bddBelow_hull {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    BddBelow ((fun ab : ℝ × ℝ => ab.1 * q + ab.2) '' majorants r c) :=
  bddBelow_interceptHull hq

lemma le_hull (hc : ContinuousOn r (Icc 0 1)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : r q ≤ hull r c q :=
  le_interceptHull hc hq

lemma hull_le_line {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {ab : ℝ × ℝ} (hab : ab ∈ majorants r c) :
    hull r c q ≤ ab.1 * q + ab.2 :=
  interceptHull_le_line hq hab

theorem concaveOn_hull (hc : ContinuousOn r (Icc 0 1)) : ConcaveOn ℝ (Icc 0 1) (hull r c) :=
  concaveOn_interceptHull hc

lemma c_le_hull_zero (hc : ContinuousOn r (Icc 0 1)) : c ≤ hull r c 0 :=
  le_interceptHull_zero hc

/- For `c > r(0)`, some majorant has intercept exactly `c`, so `hull r c 0 = c`. -/
theorem hull_zero (hc : ContinuousOn r (Icc 0 1)) (hcr : r 0 < c) : hull r c 0 = c :=
  interceptHull_zero hc hcr

/- The hull is `1`-Lipschitz in the intercept. -/
theorem abs_hull_sub_le (hc : ContinuousOn r (Icc 0 1)) {c c' q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    |hull r c q - hull r c' q| ≤ |c - c'| :=
  abs_interceptHull_sub_le hc hq

/-! ## Supporting lines of a concave curve

`le_support`, `supportIntercept`, `supportIntercept_mono` and `le_supportIntercept` are the public
`RevenueCurveLaw` versions (`HullRaise`). -/

lemma support_mem_majorants (hr : ConcaveOn ℝ (Icc 0 1) r) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : c ≤ supportIntercept r q) : (rightSlope r q, supportIntercept r q) ∈ majorants r c :=
  support_mem_interceptMajorants hr hq hc

/-! ## Bounds and locality for Lemma-2-shaped curves -/

section Shape

variable {a : ℝ} (h : Lemma2Shape r a)
include h

lemma r_one : r 1 = 0 := by rw [h.lin 1 ⟨h.lt_one.le, le_rfl⟩]; ring

/- `hull r c ≤ r + (c - r(0))` on `[0, 1]` for `c > r(0)`. -/
theorem hull_le_add (hcr : r 0 < c) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    hull r c q ≤ r q + (c - r 0) :=
  interceptHull_le_add h.concave h.cont h.zero_nonneg h.pos h.lt_one h.mono h.lin hcr hq

/- **Locality of the raise.** If `supportIntercept r q₀ ≥ c` for some `q₀ ∈ (0, 1)`, the hull
agrees with `r` on `[q₀, 1]`. -/
theorem hull_eq_of_intercept_le {q₀ : ℝ} (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1)
    (hint : c ≤ supportIntercept r q₀) {q : ℝ} (hq : q ∈ Icc q₀ 1) : hull r c q = r q :=
  interceptHull_eq_of_le_supportIntercept h.concave h.cont h.zero_nonneg h.pos h.lt_one h.mono
    h.lin hq₀ hint hq

end Shape

/-! ## The Case I.1 parameter family -/

/-- `raiseChop r a c d` is `tailor (fun q => flatAfter (hull r c) a q - d) a`, raising the
intercept of `r` to `c` via `interceptHull`, flattening above `a`, subtracting `d`, and
connecting `(a, hull r c a - d)` linearly to `(1, 0)`. -/
noncomputable def raiseChop (r : ℝ → ℝ) (a c d : ℝ) : ℝ → ℝ :=
  tailor (fun q => flatAfter (hull r c) a q - d) a

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
