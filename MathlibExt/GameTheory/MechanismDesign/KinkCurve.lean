/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.HullRaise

@[expose] public section

/-! # Selling probabilities of affine and kinked curves (Case I.1)

For a curve `r` on `[0, 1]` with `r(0) ≥ 0`:
* `sellQuantile_eq_of_forall_lt`: a quantile that sells at `p`, with no larger quantile selling, is
  `sellQuantile r p`;
* `sellQuantile_eq_div_of_affine`: if `r` is continuous, affine `b + m q` on `[0, Q]` with
  `Q = sellQuantile r β > 0` and `β Q = r(Q)`, every price `p > β` sells with probability
  `b/(p - m)` (the tail form `1 - b/(p - m)` of the value law's left CDF);
* for a concave curve affine `b + m q` on `[0, Q]`, `b > 0`, with `β Q = r(Q)` and a kink
  `∂₊r(Q) < m`: `sellQuantile_eq_div_of_kink` (probability `b/(p - m)` above `β`),
  `interceptHull_eq_segment` (the raise to `c ∈ (b, b + Q (m - ∂₊r(Q))]` is the segment from
  `(0, c)` to `(Q, r(Q))` on `[0, Q]`) and `sellQuantile_interceptHull_eq_div_of_kink` (the raised
  curve sells `c/(p - σ)` above `β`, `σ = (b + m Q - c)/Q`, for a Lemma 2 curve).

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 (Definition 2; second bullet, Figure 6(b)).
-/

open Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- **A selling quantile identified by maximality.** Assume `r(0) ≥ 0`. If `q ∈ [0, 1]` sells at
`p` (`p * q ≤ r q`) and every larger quantile `x ∈ [0, 1]` satisfies `r x < p * x`, then
`sellQuantile r p = q`. -/
theorem sellQuantile_eq_of_forall_lt (h0 : 0 ≤ r 0) {p q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hsell : p * q ≤ r q) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, q < x → r x < p * x) :
    sellQuantile r p = q := by
  refine le_antisymm (csSup_le ⟨0, zero_mem_sellSet h0 p⟩ fun x hx => ?_)
    (le_csSup (bddAbove_sellSet p) ⟨hq, hsell⟩)
  by_contra hlt
  push Not at hlt
  exact absurd hx.2 (not_le.mpr (hmax x hx.1 hlt))

/-- **Selling quantile of a curve affine up to its cutoff.** If `r` is continuous on `[0, 1]`
with `r(0) ≥ 0`, `Q = sellQuantile r β > 0`, `r(q) = b + m * q` on `[0, Q]` with `b ≥ 0`, and `β
* Q = b + m * Q`, then for every `p > β`, `sellQuantile r p = b / (p - m)`. No kink is needed.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula `1 - b / (p - m)` for
the value distributions in their setting; the curve statement here is derived. -/
theorem sellQuantile_eq_div_of_affine (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0)
    {β Q b m : ℝ}
    (hQ : sellQuantile r β = Q) (hQ0 : 0 < Q) (haff : ∀ q ∈ Icc 0 Q, r q = b + m * q)
    (hβQ : β * Q = b + m * Q) (hb : 0 ≤ b) {p : ℝ} (hp : β < p) :
    sellQuantile r p = b / (p - m) := by
  have hQmem := sellQuantile_mem hc h0 β
  rw [hQ] at hQmem
  have hmβ : m ≤ β := by
    have : b = (β - m) * Q := by linarith
    by_contra h
    push Not at h
    have : (β - m) * Q < 0 := mul_neg_of_neg_of_pos (by linarith) hQ0
    linarith
  have hpm : 0 < p - m := by linarith
  have hle : b / (p - m) ≤ Q := by
    rw [div_le_iff₀ hpm]; nlinarith
  have hmem : b / (p - m) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hb hpm.le, hle.trans hQmem.1.2⟩
  refine sellQuantile_eq_of_forall_lt h0 hmem ?_ fun x hx hlt => ?_
  · rw [haff _ ⟨hmem.1, hle⟩]
    have : b / (p - m) * (p - m) = b := div_mul_cancel₀ _ hpm.ne'
    nlinarith
  · rcases le_or_gt x Q with hxQ | hxQ
    · rw [haff x ⟨hx.1, hxQ⟩]
      rw [div_lt_iff₀ hpm] at hlt
      nlinarith
    · -- beyond `Q`, `x` does not sell at `β`
      have hns : ¬ β * x ≤ r x := fun hs => by
        have := le_csSup (bddAbove_sellSet β) (⟨hx, hs⟩ : x ∈ sellSet r β)
        rw [show sSup (sellSet r β) = Q from hQ] at this
        linarith
      push Not at hns
      nlinarith [hx.1]

section Kink

variable {Q b m β : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hQ : Q ∈ Ioo (0 : ℝ) 1)
  (haff : ∀ q ∈ Icc 0 Q, r q = b + m * q) (hb : 0 < b) (hβQ : β * Q = b + m * Q)
  (hkink : rightSlope r Q < m)
include hr hQ haff hb hβQ hkink

omit hr haff hkink in
private lemma m_lt_beta : m < β := by
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have : β = m + b / Q := by
    have : b / Q = β - m := by rw [div_eq_iff hQ0]; linarith
    linarith
  rw [this]; have := div_pos hb hQ.1; linarith

/-- For `q ≥ Q`, `r q ≤ β q`, strictly for `q > Q`. -/
private lemma lt_beta_mul {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hQx : Q < x) : r x < β * x := by
  have hs := le_support hr hQ hx
  have hmβ := m_lt_beta hQ hb hβQ
  have hrQ : r Q = β * Q := by rw [haff Q ⟨hQ.1.le, le_rfl⟩, hβQ]
  rw [hrQ] at hs
  have : rightSlope r Q * (x - Q) < β * (x - Q) :=
    mul_lt_mul_of_pos_right (hkink.trans hmβ) (sub_pos.mpr hQx)
  linarith

/-- **Selling quantile of a kinked affine curve.** Let `r` be concave on `[0, 1]` with `r(0) ≥
0`, affine `r(q) = b + m * q` on `[0, Q]` with `b > 0`, `Q ∈ (0, 1)`, `β * Q = b + m * Q`, and
`rightSlope r Q < m` (a kink at `Q`). For every `p > β`, `sellQuantile r p = b / (p - m)`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula `1 - b / (p - m)` for
the value distributions in their setting; the curve statement here is derived. -/
theorem sellQuantile_eq_div_of_kink (h0 : 0 ≤ r 0) {p : ℝ} (hp : β < p) :
    sellQuantile r p = b / (p - m) := by
  have hmβ := m_lt_beta hQ hb hβQ
  have hpm : 0 < p - m := by linarith
  have hle : b / (p - m) ≤ Q := by
    rw [div_le_iff₀ hpm]; nlinarith [hQ.1]
  have hmem : b / (p - m) ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hb hpm).le, hle.trans hQ.2.le⟩
  refine sellQuantile_eq_of_forall_lt h0 hmem ?_ fun x hx hlt => ?_
  · rw [haff _ ⟨hmem.1, hle⟩]; field_simp; nlinarith
  · rcases le_or_gt x Q with hxQ | hxQ
    · rw [haff x ⟨hx.1, hxQ⟩]
      rw [div_lt_iff₀ hpm] at hlt
      nlinarith
    · have := lt_beta_mul hr hQ haff hb hβQ hkink hx hxQ
      nlinarith [hx.1, hQ.1]

omit hb hβQ hkink in
/-- **The raise on the affine part is a segment.** Let `r` be concave and continuous on `[0,
1]`, with `Q ∈ (0, 1)` and `r(q) = b + m * q` on `[0, Q]`. If `b < c ≤ b + Q * (m - rightSlope r
Q)`, then for every `q ∈ [0, Q]`, `interceptHull r c q = c + (b + m * Q - c) / Q * q`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3, Case I.1 (Figure 6(b)). -/
theorem interceptHull_eq_segment (hc : ContinuousOn r (Icc 0 1)) {c : ℝ} (hbc : b < c)
    (hcQ : c ≤ b + Q * (m - rightSlope r Q)) {q : ℝ} (hq : q ∈ Icc 0 Q) :
    interceptHull r c q = c + (b + m * Q - c) / Q * q := by
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have hr0 : r 0 = b := by rw [haff 0 ⟨le_rfl, hQ.1.le⟩]; ring
  have hqI : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1, hq.2.trans hQ.2.le⟩
  set σ := (b + m * Q - c) / Q
  have hσ : rightSlope r Q ≤ σ := by
    simp only [σ]; rw [le_div_iff₀ hQ.1]; nlinarith
  apply le_antisymm
  · -- the segment's line is a majorant
    have hmaj : (σ, c) ∈ interceptMajorants r c := by
      refine ⟨le_rfl, fun x hx => ?_⟩
      simp only
      rcases le_or_gt x Q with hxQ | hxQ
      · rw [haff x ⟨hx.1, hxQ⟩]
        simp only [σ]
        have : (b + m * Q - c) / Q * x = (m - (c - b) / Q) * x := by field_simp; ring
        rw [this]
        have : (c - b) / Q * x ≤ c - b := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hQ.1]; nlinarith [hx.1]
        nlinarith
      · have hs := le_support hr hQ hx
        rw [haff Q ⟨hQ.1.le, le_rfl⟩] at hs
        have hline : b + m * Q = c + σ * Q := by simp only [σ]; field_simp; ring
        have : rightSlope r Q * (x - Q) ≤ σ * (x - Q) :=
          mul_le_mul_of_nonneg_right hσ (sub_nonneg.mpr hxQ.le)
        nlinarith
    have := interceptHull_le_line hqI hmaj
    simp only at this; linarith
  · -- concavity between `0` and `Q`
    have hcv : ConcaveOn ℝ (Icc 0 1) (interceptHull r c) := concaveOn_interceptHull hc
    have h0' : interceptHull r c 0 = c := interceptHull_zero hc (by rw [hr0]; exact hbc)
    have hint : c ≤ supportIntercept r Q := by
      simp only [supportIntercept]; rw [haff Q ⟨hQ.1.le, le_rfl⟩]; nlinarith
    have hQeq : interceptHull r c Q = b + m * Q := by
      rw [show interceptHull r c Q = r Q from by
        apply le_antisymm _ (le_interceptHull hc ⟨hQ.1.le, hQ.2.le⟩)
        have := interceptHull_le_line (c := c) (⟨hQ.1.le, hQ.2.le⟩ : Q ∈ Icc (0 : ℝ) 1)
          (support_mem_interceptMajorants hr hQ hint)
        simp only [supportIntercept] at this; linarith]
      exact haff Q ⟨hQ.1.le, le_rfl⟩
    set t := q / Q
    have ht0 : 0 ≤ t := div_nonneg hq.1 hQ.1.le
    have ht1 : t ≤ 1 := by rw [div_le_one hQ.1]; exact hq.2
    have hcomb : (1 - t) * 0 + t * Q = q := by simp only [t]; field_simp; ring
    have hcc := hcv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
      (⟨hQ.1.le, hQ.2.le⟩ : Q ∈ Icc (0 : ℝ) 1) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hcc
    rw [hcomb, h0', hQeq] at hcc
    have : c + σ * q = (1 - t) * c + t * (b + m * Q) := by
      simp only [σ, t]; field_simp; ring
    linarith

/-- **Selling quantile after the raise.** Let `r` be continuous and concave on `[0, 1]`, with
`r(0) ≥ 0`. Suppose `0 < Q < 1`, `r(q) = b + m * q` on `[0, Q]`, `b > 0`, `β * Q = r(Q)` and
`rightSlope r Q < m`. For some `0 < a < 1`, suppose `r` is nondecreasing on `[0, a]` and `r(q) =
r(a) * (1 - q) / (1 - a)` on `[a, 1]`. If `b < c ≤ b + Q * (m - rightSlope r Q)` and `p > β`,
then `sellQuantile (interceptHull r c) p = c / (p - σ)`, where `σ = (r(Q) - c) / Q`.

Source: Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1,
§4.3, Definition 2 and Case I.1, give the corresponding left-CDF formula for the value
distributions in their setting; the curve statement here is derived. -/
theorem sellQuantile_interceptHull_eq_div_of_kink {a : ℝ} (hc : ContinuousOn r (Icc 0 1))
    (h0r : 0 ≤ r 0)
    (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a))
    {c : ℝ} (hbc : b < c)
    (hcQ : c ≤ b + Q * (m - rightSlope r Q)) {p : ℝ} (hp : β < p) :
    sellQuantile (interceptHull r c) p = c / (p - (b + m * Q - c) / Q) := by
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have hr0 : r 0 = b := by rw [haff 0 ⟨le_rfl, hQ.1.le⟩]; ring
  have hmβ := m_lt_beta hQ hb hβQ
  set σ := (b + m * Q - c) / Q
  have hσβ : σ < β := by
    have : β = (b + m * Q) / Q := by rw [eq_div_iff hQ0]; linarith
    simp only [σ]; rw [this]
    exact div_lt_div_of_pos_right (by linarith) hQ.1
  have hpσ : 0 < p - σ := by linarith
  have hc0 : 0 < c := by linarith
  have hle : c / (p - σ) ≤ Q := by
    rw [div_le_iff₀ hpσ]
    have : c = (β - σ) * Q := by
      simp only [σ]; field_simp; linarith
    nlinarith [hQ.1]
  have hmem : c / (p - σ) ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hc0 hpσ).le, hle.trans hQ.2.le⟩
  have h0 : 0 ≤ interceptHull r c 0 := by
    rw [interceptHull_zero hc (by rw [hr0]; exact hbc)]; exact hc0.le
  have hseg := fun q (hq : q ∈ Icc 0 Q) =>
    interceptHull_eq_segment hr hQ haff hc hbc hcQ hq
  have hint : c ≤ supportIntercept r Q := by
    simp only [supportIntercept]; rw [haff Q ⟨hQ.1.le, le_rfl⟩]; nlinarith
  refine sellQuantile_eq_of_forall_lt h0 hmem ?_ fun x hx hlt => ?_
  · rw [hseg _ ⟨hmem.1, hle⟩]
    have hx : c / (p - σ) * (p - σ) = c := div_mul_cancel₀ _ hpσ.ne'
    change p * (c / (p - σ)) ≤ c + σ * (c / (p - σ))
    nlinarith
  · rcases le_or_gt x Q with hxQ | hxQ
    · rw [hseg x ⟨hx.1, hxQ⟩]
      rw [div_lt_iff₀ hpσ] at hlt
      change c + σ * x < p * x
      nlinarith
    · -- on `[Q, 1]` the hull is `r`
      have hxeq : interceptHull r c x = r x :=
        interceptHull_eq_of_le_supportIntercept hr hc h0r ha0 ha1 hmono hlin hQ hint ⟨hxQ.le, hx.2⟩
      rw [hxeq]
      have := lt_beta_mul hr hQ haff hb hβQ hkink hx hxQ
      nlinarith [hx.1, hQ.1]

end Kink

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
