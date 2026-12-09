/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.CaseI1
public import MathlibExt.GameTheory.MechanismDesign.KinkCurve

@[expose] public section

/-! # Case I.1, second bullet: a kink at `q_β` and a negative right derivative

Buyer `k` is affine on `[0, Q]` (`r(q) = b + m q`, `b > 0`), sells exactly `Q` at `β`
(`βQ = b + mQ`), and has a kink at `Q` (`∂₊r(Q) < m`). Raising its intercept by `Δ` replaces the
segment by the one from `(0, b + Δ)` to `(Q, r(Q))`; above `β` the selling probability moves from
`b/(p - m)` to `(b + Δ)/(p - m + Δ/Q)`, an increase of `Δ (p - β)/((p - m + Δ/Q)(p - m))`, which is
first order in `p - β`. A negative right derivative of anonymous revenue at `β` absorbs it.

* `hull_eq_segment`: the raised curve on `[0, Q]` is the segment.
* `sellQuantile_eq_of_max`, `sellQuantile_affine`, `sellQuantile_hull_affine`: the explicit
  selling probabilities above `β`.
  These four are wrappers of the public `KinkCurve`; the public receipt-level second bullet is
  `SingleItemPricing.exists_interceptHull_feasible_of_kink` (`HullRaiseKink`). `bullet2` stays on
  the scalar `apCurve` because its callers do not supply concavity of every buyer.
* `bullet2`: under these hypotheses, `AP(β) = 1`, feasibility above `1`, strictness above `β`,
  `Σ rᵢ(0) < 1` and `HasDerivWithinAt AP d (Ioi β) β` with `d < 0`, some raise `c > r_k(0)` keeps
  the instance feasible. The case `b = 0` (an atom of buyer `k` at `β`) is not covered. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ}

/- A selling quantile identified by its maximality. -/
lemma sellQuantile_eq_of_max (h0 : 0 ≤ r 0) {p q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (hsell : p * q ≤ r q) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, q < x → r x < p * x) :
    sellQuantile r p = q :=
  sellQuantile_eq_of_forall_lt h0 hq hsell hmax

section Kink

variable {Q b m β : ℝ} (hr : ConcaveOn ℝ (Icc 0 1) r) (hQ : Q ∈ Ioo (0 : ℝ) 1)
  (haff : ∀ q ∈ Icc 0 Q, r q = b + m * q) (hb : 0 < b) (hβQ : β * Q = b + m * Q)
  (hkink : rightSlope r Q < m)
include hr hQ haff hb hβQ hkink

omit hr haff hkink in
lemma m_lt_beta : m < β := by
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have : β = m + b / Q := by
    have : b / Q = β - m := by rw [div_eq_iff hQ0]; linarith
    linarith
  rw [this]; have := div_pos hb hQ.1; linarith

/- Above `β`, the affine buyer sells `b/(p - m)`. -/
theorem sellQuantile_affine (h0 : 0 ≤ r 0) {p : ℝ} (hp : β < p) :
    sellQuantile r p = b / (p - m) :=
  sellQuantile_eq_div_of_kink hr hQ haff hb hβQ hkink h0 hp

omit hb hβQ hkink in
/- The raised curve is the segment from `(0, c)` to `(Q, r Q)` on `[0, Q]`, for
`b < c ≤ b + Q (m - ∂₊r(Q))`. -/
theorem hull_eq_segment (hc : ContinuousOn r (Icc 0 1)) {c : ℝ} (hbc : b < c)
    (hcQ : c ≤ b + Q * (m - rightSlope r Q)) {q : ℝ} (hq : q ∈ Icc 0 Q) :
    hull r c q = c + (b + m * Q - c) / Q * q :=
  interceptHull_eq_segment hr hQ haff hc hbc hcQ hq

/-- For `r` concave and continuous on `[0, 1]` with `Lemma2Shape r a`, `Q ∈ (0, 1)`, `r q = b +
m * q` on `[0, Q]` with `b > 0`, `β * Q = b + m * Q`, `rightSlope r Q < m`, `b < c ≤ b + Q * (m
- rightSlope r Q)`, and `p > β`, `sellQuantile (hull r c) p = c / (p - (b + m * Q - c) / Q)`. -/
theorem sellQuantile_hull_affine {a : ℝ} (hk : Lemma2Shape r a) (hc : ContinuousOn r (Icc 0 1))
    {c : ℝ} (hbc : b < c)
    (hcQ : c ≤ b + Q * (m - rightSlope r Q)) {p : ℝ} (hp : β < p) :
    sellQuantile (hull r c) p = c / (p - (b + m * Q - c) / Q) :=
  sellQuantile_interceptHull_eq_div_of_kink hr hQ haff hb hβQ hkink hc hk.zero_nonneg
    hk.pos hk.lt_one hk.mono hk.lin hbc hcQ hp

end Kink

/-! ## Anonymous revenue after replacing one buyer -/

lemma apCurve_update_sub {N : ℕ} (rr : Fin N → ℝ → ℝ) (k : Fin N) (f : ℝ → ℝ) (p : ℝ) :
    apCurve (Function.update rr k f) p - apCurve rr p =
      p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) *
        (sellQuantile f p - sellQuantile (rr k) p) := by
  unfold apCurve
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => 1 - sellQuantile (rr i) p) (Finset.mem_univ k)]
  have : ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (Function.update rr k f i) p) =
      ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

lemma prod_erase_mem {N : ℕ} (rr : Fin N → ℝ → ℝ) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (p : ℝ) :
    ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2],
    Finset.prod_le_one₀ (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2])
      (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.1])⟩

/-! ## The second bullet -/

/-- **Feasible intercept raise at an affine kink under negative right derivative.** For `N`
buyers with curves `rr i` continuous on `[0, 1]` and `0 ≤ rr i 0`, buyer `k` having `Lemma2Shape
(rr k) a`, `Q ∈ (0, 1)` with `rr k q = b + m * q` on `[0, Q]`, `b > 0`, `1 < β`, `β * Q = b + m
* Q`, `rightSlope (rr k) Q < m`, `b < rr k a`, `apCurve rr p ≤ 1` for `p > 1`, `apCurve rr β =
1`, `apCurve rr p < 1` for `p > β`, `HasDerivWithinAt (apCurve rr) d (Ici β) β` with `d < 0`,
and `∑ i, rr i 0 < 1`: there exists `c > b` such that `apCurve (Function.update rr k (hull (rr
k) c)) p ≤ 1` for all `p > 1` and `Lemma2Shape (hull (rr k) c) a`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Case I.1, second
bullet). -/
theorem bullet2 {N : ℕ} {rr : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (hk : Lemma2Shape (rr k) a) {Q b m β : ℝ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (haff : ∀ q ∈ Icc 0 Q, rr k q = b + m * q) (hb : 0 < b)
    (hβQ : β * Q = b + m * Q) (hkink : rightSlope (rr k) Q < m) (hra : rr k 0 < rr k a)
    (hβ : 1 < β) (hfeas : ∀ p > 1, apCurve rr p ≤ 1) (hAPβ : apCurve rr β = 1)
    {d : ℝ} (hder : HasDerivWithinAt (apCurve rr) d (Ioi β) β) (hd : d < 0)
    (hstrict : ∀ p > β, apCurve rr p < 1) (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, apCurve (Function.update rr k (hull (rr k) c)) p ≤ 1) ∧
      Lemma2Shape (hull (rr k) c) a := by
  have hr := hk.concave
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have hr0 : rr k 0 = b := by rw [haff 0 ⟨le_rfl, hQ.1.le⟩]; ring
  have hmβ := m_lt_beta hQ hb hβQ
  have hbQ : b / Q = β - m := by rw [div_eq_iff hQ0]; linarith
  -- the right derivative gives a linear margin on `(β, β + δ₁)`
  have hslope := hder.limsup_slope_le (show d < d / 2 by linarith)
  rw [show Ioi β \ {β} = Ioi β by ext; simp] at hslope
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hslope
  set v₁ := (β + u) / 2
  have hβv₁ : β < v₁ := by simp only [v₁]; linarith [mem_Ioi.mp hu]
  have hmargin : ∀ p ∈ Ioc β v₁, apCurve rr p ≤ 1 + d / 2 * (p - β) := by
    intro p hp
    have hp' : p ∈ Ioo β u :=
      ⟨hp.1, lt_of_le_of_lt hp.2 (by simp only [v₁]; linarith [mem_Ioi.mp hu])⟩
    have := hsub hp'
    simp only [mem_ofPred_eq, slope_def_field, hAPβ] at this
    have hpβ : 0 < p - β := sub_pos.mpr hp.1
    rw [div_lt_iff₀ hpβ] at this
    linarith
  -- admissible raises
  set Δ₀ := min (min (Q * (m - rightSlope (rr k) Q)) (rr k a - rr k 0))
    ((-d / 2) * (b / Q) ^ 2 / v₁)
  have hv₁0 : 0 < v₁ := by linarith
  have hΔ₀ : 0 < Δ₀ := lt_min (lt_min (mul_pos hQ.1 (by linarith)) (by linarith))
    (div_pos (mul_pos (by linarith) (by positivity)) hv₁0)
  set good : ℝ → Prop := fun Δ => 0 < Δ ∧ Δ ≤ Δ₀
  have hgood : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), good Δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hΔ₀)] with Δ h1 h2
    exact ⟨h1, h2.le⟩
  have hΔ1 : ∀ {Δ}, good Δ → Δ ≤ Q * (m - rightSlope (rr k) Q) := fun hΔ =>
    hΔ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hΔ2 : ∀ {Δ}, good Δ → Δ ≤ rr k a - rr k 0 := fun hΔ =>
    hΔ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hΔ3 : ∀ {Δ}, good Δ → Δ ≤ (-d / 2) * (b / Q) ^ 2 / v₁ := fun hΔ =>
    hΔ.2.trans (min_le_right _ _)
  have hint : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ supportIntercept (rr k) Q := fun hΔ => by
    simp only [supportIntercept]; rw [haff Q ⟨hQ.1.le, le_rfl⟩, hr0]; nlinarith [hΔ1 hΔ]
  have hcQ : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ b + Q * (m - rightSlope (rr k) Q) := fun hΔ => by
    rw [hr0]; linarith [hΔ1 hΔ]
  classical
  set R : ℝ → Fin N → ℝ → ℝ := fun Δ =>
    if good Δ then Function.update rr k (hull (rr k) (rr k 0 + Δ)) else rr
  have hRgood : ∀ {Δ}, good Δ → R Δ = Function.update rr k (hull (rr k) (rr k 0 + Δ)) :=
    fun hΔ => ite_eq_left hΔ
  have hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε := by
    intro i ε hε
    filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have h1 := le_hull (c := rr i 0 + Δ) (hc i) hq
      have h2 := hull_le_add hk (c := rr i 0 + Δ) (by linarith [hΔ.1]) hq
      rw [abs_lt]; constructor <;> linarith
    · rw [Function.update_of_ne hik]; simpa using hε
  have hR0 : ∀ Δ i, 0 ≤ R Δ i 0 := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact (h0 i).trans (le_hull (hc i) ⟨le_rfl, zero_le_one⟩)
      · rw [Function.update_of_ne hik]; exact h0 i
    · simp only [R, ite_eq_right hΔ]; exact h0 i
  have hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact continuousOn_hull hk hQ (by linarith [hΔ.1]) (hint hΔ)
      · rw [Function.update_of_ne hik]; exact hc i
    · simp only [R, ite_eq_right hΔ]; exact hc i
  have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₁ → apCurve (R Δ) p ≤ 1 := by
    filter_upwards [hgood] with Δ hΔ p hp hpv
    rw [hRgood hΔ]
    rcases le_or_gt p β with hpβ | hpβ
    · -- prices up to `β`: unchanged
      refine (le_of_eq (apCurve_congr fun i => ?_)).trans (hfeas p hp)
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        have hsell : Q ≤ sellQuantile (rr i) p := by
          refine le_csSup (bddAbove_sellSet p) ⟨⟨hQ.1.le, hQ.2.le⟩, ?_⟩
          rw [haff Q ⟨hQ.1.le, le_rfl⟩, ← hβQ]
          exact mul_le_mul_of_nonneg_right hpβ hQ.1.le
        exact sellQuantile_eq_of_eqOn_tail (h0 i) (fun q hq => le_hull (hc i) hq)
          (fun q hq => hull_eq_of_intercept_le hk hQ (hint hΔ) hq) hsell
      · rw [Function.update_of_ne hik]
    · -- prices in `(β, v₁]`: first-order estimate
      have hdiff := apCurve_update_sub rr k (hull (rr k) (rr k 0 + Δ)) p
      have hG := prod_erase_mem rr hc h0 k p
      have hbc : b < rr k 0 + Δ := by rw [hr0]; linarith [hΔ.1]
      set w := p - m
      have hw : b / Q ≤ w := by rw [hbQ]; simp only [w]; linarith
      have hbQpos : 0 < b / Q := div_pos hb hQ.1
      have hwpos : 0 < w := lt_of_lt_of_le hbQpos hw
      have hw0 : w ≠ 0 := hwpos.ne'
      have hwΔ : 0 < w + Δ / Q := by have := div_pos hΔ.1 hQ.1; linarith
      have hwΔ0 : w + Δ / Q ≠ 0 := hwΔ.ne'
      have hsn : sellQuantile (hull (rr k) (rr k 0 + Δ)) p = (b + Δ) / (w + Δ / Q) := by
        rw [sellQuantile_hull_affine hr hQ haff hb hβQ hkink hk (hc k) hbc (hcQ hΔ) hpβ, hr0]
        congr 1; simp only [w]; field_simp; ring
      have hso : sellQuantile (rr k) p = b / w :=
        sellQuantile_affine hr hQ haff hb hβQ hkink (h0 k) hpβ
      rw [hsn, hso] at hdiff
      have hincr : (b + Δ) / (w + Δ / Q) - b / w ≤ Δ * (p - β) / (b / Q) ^ 2 := by
        have heq : (b + Δ) / (w + Δ / Q) - b / w = Δ * (w - b / Q) / ((w + Δ / Q) * w) := by
          rw [div_sub_div _ _ hwΔ0 hw0]; congr 1; ring
        rw [heq, show w - b / Q = p - β by rw [hbQ]; simp only [w]; ring]
        apply div_le_div_of_nonneg_left (mul_nonneg hΔ.1.le (by linarith)) (by positivity)
        have : b / Q * (b / Q) ≤ (w + Δ / Q) * w := by
          have := div_pos hΔ.1 hQ.1
          nlinarith
        nlinarith
      have hpos : 0 ≤ (b + Δ) / (w + Δ / Q) - b / w := by
        have heq : (b + Δ) / (w + Δ / Q) - b / w = Δ * (w - b / Q) / ((w + Δ / Q) * w) := by
          rw [div_sub_div _ _ hwΔ0 hw0]; congr 1; ring
        rw [heq]; exact div_nonneg (mul_nonneg hΔ.1.le (by linarith)) (by positivity)
      have hm := hmargin p ⟨hpβ, hpv⟩
      have hpβ' : 0 < p - β := sub_pos.mpr hpβ
      -- `p · G · incr ≤ v₁ · Δ (p - β)/(b/Q)² ≤ (-d/2)(p - β)`
      have hb2 : 0 < (b / Q) ^ 2 := by positivity
      have hstep : p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) *
          ((b + Δ) / (w + Δ / Q) - b / w) ≤ v₁ * (Δ * (p - β) / (b / Q) ^ 2) := by
        have h1 : p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) ≤ v₁ := by
          have := mul_le_of_le_one_right (by linarith : (0 : ℝ) ≤ p) hG.2; linarith
        have h2 : 0 ≤ p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) :=
          mul_nonneg (by linarith) hG.1
        calc _ ≤ v₁ * ((b + Δ) / (w + Δ / Q) - b / w) := mul_le_mul_of_nonneg_right h1 hpos
          _ ≤ _ := mul_le_mul_of_nonneg_left hincr hv₁0.le
      have hΔd : v₁ * (Δ * (p - β) / (b / Q) ^ 2) ≤ (-d / 2) * (p - β) := by
        have := hΔ3 hΔ
        rw [le_div_iff₀ hv₁0] at this
        rw [mul_div_assoc', div_le_iff₀ hb2]
        nlinarith
      linarith
  have hev := eventually_raise_feasible hc h0 htail hv₁0
    (fun p hp => hstrict p (lt_of_lt_of_le hβv₁ hp)) hR hR0 hRc hloc
  obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
  refine ⟨rr k 0 + Δ, by linarith [hΔ.1], fun p hp => ?_,
    lemma2Shape_hull hk hQ (by linarith [hΔ.1]) (hint hΔ) (by linarith [hΔ2 hΔ])⟩
  have := hfΔ p hp
  rwa [hRgood hΔ] at this

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
