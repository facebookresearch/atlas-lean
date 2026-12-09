/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.ReChop

@[expose] public section

/-! # Toward the case split at a non-critical maximizer

For a feasible instance with `β` (anonymous revenue `1` at `β`, strictly less above), every
Lemma-2-shaped buyer `k` that sells at `β` (`Q = sellQuantile r_k β > 0`) and has
`r_k(0) < r_k(a)` either admits a feasible strict raise (`bullet1`), or is affine on `[0, Q]`;
in the
affine case its law above `β` has the tail form of Definition 2 / `lemma11`:
`leftCDF (valueLaw r_k) p = 1 - b/(p - m)` for every `p > β`, with `b = r_k(0) ≥ 0`
(`raise_or_tailForm`). -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ}

/- Above `β`, a curve affine on `[0, Q]` with `Q = sellQuantile r β` sells `b/(p - m)`; no kink
and no sign of `b` beyond `b ≥ 0` is needed. -/
theorem sellQuantile_affine_of_sell (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) {β Q b m : ℝ}
    (hQ : sellQuantile r β = Q) (hQ0 : 0 < Q) (haff : ∀ q ∈ Icc 0 Q, r q = b + m * q)
    (hβQ : β * Q = b + m * Q) (hb : 0 ≤ b) {p : ℝ} (hp : β < p) :
    sellQuantile r p = b / (p - m) :=
  sellQuantile_eq_div_of_affine hc h0 hQ hQ0 haff hβQ hb hp

/-- **Feasible intercept raise or rational tail above `β`.** For `N` curves `rr i` continuous on
`[0, 1]` with `0 ≤ rr i 0`, buyer `k` having `Lemma2Shape (rr k) a` and `rr k 0 < rr k a`, `1 <
β`, `0 < sellQuantile (rr k) β`, `apCurve rr p ≤ 1` for `p > 1`, `apCurve rr p < 1` for `p > β`,
and `∑ i, rr i 0 < 1`: either there exists `c > rr k 0` keeping `apCurve (Function.update rr k
(hull (rr k) c)) p ≤ 1` for all `p > 1` and `Lemma2Shape (hull (rr k) c) a`, or there exists `m
: ℝ` such that `leftCDF (valueLaw (rr k)) p = 1 - rr k 0 / (p - m)` for every `p > β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Case I.1 and Definition
2). -/
theorem raise_or_tailForm {N : ℕ} {rr : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (hk : Lemma2Shape (rr k) a)
    (hra : rr k 0 < rr k a) {β : ℝ} (hβ : 1 < β) (hQ0 : 0 < sellQuantile (rr k) β)
    (hfeas : ∀ p > 1, apCurve rr p ≤ 1) (hstrict : ∀ p > β, apCurve rr p < 1)
    (htail : ∑ i, rr i 0 < 1) :
    (∃ c > rr k 0, (∀ p > 1, apCurve (Function.update rr k (hull (rr k) c)) p ≤ 1) ∧
      Lemma2Shape (hull (rr k) c) a) ∨
    ∃ m, ∀ p > β, leftCDF (valueLaw (rr k)) p = 1 - rr k 0 / (p - m) := by
  set Q := sellQuantile (rr k) β
  have hQmem := sellQuantile_mem (hc k) (h0 k) β
  by_cases haff : ∃ m, ∀ q ∈ Icc 0 Q, rr k q = rr k 0 + m * q
  · obtain ⟨m, hm⟩ := haff
    right
    refine ⟨m, fun p hp => ?_⟩
    rw [leftCDF_valueLaw hk.concave (hc k) (h0 k)]
    -- `β Q = r Q` when `Q < 1`, and `β ≤ r 1 / 1` otherwise; use the affine form at `Q`
    have hβQ : β * Q = rr k 0 + m * Q := by
      rw [← hm Q ⟨hQ0.le, le_rfl⟩]
      refine le_antisymm hQmem.2 ?_
      -- if `β Q < r Q`, nearby larger quantiles still sell, contradicting maximality
      by_contra hlt
      push Not at hlt
      rcases eq_or_lt_of_le hQmem.1.2 with hQ1 | hQ1
      · -- `Q = 1`: then `r 1 = 0` and `β · 1 < 0` is impossible
        have hQ1' : Q = 1 := hQ1
        have h1 : rr k Q = 0 := by rw [hQ1']; exact r_one hk
        have h2 : β * Q = β := by rw [hQ1', mul_one]
        linarith
      · have hcont : ContinuousWithinAt (fun q => rr k q - β * q) (Icc 0 1) Q :=
          ((hc k) Q hQmem.1).sub (continuousWithinAt_const.mul continuousWithinAt_id)
        have hpos : 0 < rr k Q - β * Q := by linarith
        have hev : ∀ᶠ q in 𝓝[Icc 0 1] Q, 0 < rr k q - β * q := hcont.eventually (lt_mem_nhds hpos)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨ε, hε, hεq⟩ := hev
        set x := min (Q + ε / 2) 1
        have hxQ : Q < x := lt_min (by linarith) hQ1
        have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hQ0.le.trans hxQ.le, min_le_right _ _⟩
        have hdist : dist x Q < ε := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxQ)]
          have : x ≤ Q + ε / 2 := min_le_left _ _
          linarith
        have := hεq hdist hxI
        have hsell : x ∈ sellSet (rr k) β := ⟨hxI, by linarith⟩
        have h3 : x ≤ Q := le_csSup (bddAbove_sellSet β) hsell
        linarith
    exact congrArg (fun t => 1 - t)
      (sellQuantile_affine_of_sell (hc k) (h0 k) rfl hQ0 hm hβQ (h0 k) hp)
  · left
    obtain ⟨q₀, hq₀, hint⟩ := exists_supportIntercept_gt hk.concave (hc k) hQ0 hQmem.1.2 haff
    have hq₀1 : q₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq₀.1, lt_of_lt_of_le hq₀.2 hQmem.1.2⟩
    have hβv := lt_price_of_supportIntercept_pos hk.concave hq₀1 hq₀.2 hQmem.1.2 hQmem.2
      (lt_of_le_of_lt (h0 k) hint)
    exact bullet1 hc h0 hk hq₀1 hint hra hβ hβv hfeas hstrict htail

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
