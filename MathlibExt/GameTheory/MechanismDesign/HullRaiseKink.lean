/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.KinkCurve
public import MathlibExt.GameTheory.MechanismDesign.HullRaiseReceipt
import MathlibExt.GameTheory.MechanismDesign.SellQuantileLimit
import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! # Case I.1, second bullet, and the case split: raises of an affine buyer

Independent buyers `i` have the value laws `valueLaw rᵢ` of curves continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`; `F(p) = ∫ anonymousReceipt p ∂(Measure.pi fun i => valueLaw rᵢ)` is the
expected receipt of the common posted price `p`. Buyer `k` has the shape of Lemma 2 with peak
quantile `a`.

* `exists_interceptHull_feasible_of_kink` (second bullet): buyer `k` is affine `b + m q` on `[0, Q]`
  with `b > 0`, sells exactly `Q` at `β` (`β Q = r_k(Q)`) and has a kink `∂₊r_k(Q) < m`. If
  `F ≤ 1` on `(1, ∞)`, `F(β) = 1`, `F` has the right derivative `d < 0` at `β`
  (`HasDerivWithinAt F d (Ioi β) β`), `F < 1` above `β` and `∑ᵢ rᵢ(0) < 1`, some raised intercept
  `c > r_k(0)` keeps `F ≤ 1` on `(1, ∞)` and the raised curve has the shape of Lemma 2.
  The case `b = 0` (an atom of buyer `k` at `β`) is not covered.
* `exists_interceptHull_feasible_or_tail` (the case split): if buyer `k` sells at `β`
  (`sellQuantile r_k β > 0`) and `r_k(0) < r_k(a)`, then either the first bullet gives a feasible
  raise, or `r_k` is affine on `[0, sellQuantile r_k β]` and its value law has the tail form
  `Pr[v < p] = 1 - r_k(0)/(p - m)` at every price `p > β`.

The proofs rewrite receipts as `p (1 - ∏ᵢ (1 - sellQuantile rᵢ p))` (`expectedAnonymousRevenue_eq`,
`valueLaw_real_Iio`) to compare the receipts of a raised and an unraised instance price by price.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 (first and second bullets, Definition 2).
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private lemma receipt_eq {N : ℕ} (rr : Fin N → ℝ → ℝ) (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i))
    (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1)) (h0 : ∀ i, 0 ≤ rr i 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (1 - ∏ i, (1 - sellQuantile (rr i) p)) := by
  rw [expectedAnonymousRevenue_eq]
  congr 2
  exact Finset.prod_congr rfl fun i _ => valueLaw_real_Iio (hr i) (hc i) (h0 i) p

/-- Replacing one buyer's curve changes the receipt by the change of that buyer's selling
probability, weighted by the others' refusal probabilities. -/
private lemma receipt_update_sub {N : ℕ} (rr : Fin N → ℝ → ℝ)
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (f : ℝ → ℝ) (hf : ConcaveOn ℝ (Icc 0 1) f)
    (hfc : ContinuousOn f (Icc 0 1)) (hf0 : 0 ≤ f 0) (p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (Function.update rr k f i)) -
        ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) =
      p * (∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p)) *
        (sellQuantile f p - sellQuantile (rr k) p) := by
  have hu : ∀ i, ConcaveOn ℝ (Icc 0 1) (Function.update rr k f i) ∧
      ContinuousOn (Function.update rr k f i) (Icc 0 1) ∧ 0 ≤ Function.update rr k f i 0 := by
    intro i
    by_cases hik : i = k
    · subst hik; simp only [Function.update_self]; exact ⟨hf, hfc, hf0⟩
    · simp only [Function.update_of_ne hik]; exact ⟨hr i, hc i, h0 i⟩
  rw [receipt_eq _ (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2),
    receipt_eq rr hr hc h0,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun i => 1 - sellQuantile (rr i) p) (Finset.mem_univ k)]
  have : ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (Function.update rr k f i) p) =
      ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [this, Function.update_self]
  ring

private lemma prod_erase_mem {N : ℕ} (rr : Fin N → ℝ → ℝ) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) (k : Fin N) (p : ℝ) :
    ∏ i ∈ Finset.univ.erase k, (1 - sellQuantile (rr i) p) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2],
    Finset.prod_le_one₀ (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.2])
      (fun i _ => by linarith [(sellQuantile_mem (hc i) (h0 i) p).1.1])⟩

/-- **Case I.1, second bullet (feasible intercept raise at a kink).** Let `rr : Fin N → ℝ → ℝ`
be curves concave and continuous on `[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v,
anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))`. Suppose buyer `k` has the Lemma 2
shape with `0 < a < 1` (monotone on `[0, a]`, linear `(rr k a) * (1 - q) / (1 - a)` on `[a, 1]`,
with `rr k 0 < rr k a`), is affine `rr k q = b + m * q` on `[0, Q]` for `Q ∈ (0, 1)` and `b >
0`, satisfies `β * Q = b + m * Q` for `β > 1`, and has a kink `rightSlope (rr k) Q < m`. If `F ≤
1` on `(1, ∞)`, `F(β) = 1`, `HasDerivWithinAt F d (Ioi β) β` with `d < 0`, `F < 1` on `(β, ∞)`,
and `∑ i, rr i 0 < 1`, then there exists `c > rr k 0` such that replacing `rr k` with
`interceptHull (rr k) c` preserves `F ≤ 1` on `(1, ∞)` and preserves concavity, continuity,
nonnegative intercept, and the Lemma 2 shape.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1 (second bullet). -/
theorem exists_interceptHull_feasible_of_kink {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) {Q b m β : ℝ}
    (hQ : Q ∈ Ioo (0 : ℝ) 1) (haff : ∀ q ∈ Icc 0 Q, rr k q = b + m * q) (hb : 0 < b)
    (hβQ : β * Q = b + m * Q) (hkink : rightSlope (rr k) Q < m) (hra : rr k 0 < rr k a)
    (hβ : 1 < β)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hAPβ : ∫ v, anonymousReceipt β v ∂Measure.pi (fun i => valueLaw (rr i)) = 1) {d : ℝ}
    (hder : HasDerivWithinAt
      (fun p => ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i))) d (Ioi β) β)
    (hd : d < 0)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a) := by
  have hQ0 : Q ≠ 0 := hQ.1.ne'
  have hr0 : rr k 0 = b := by rw [haff 0 ⟨le_rfl, hQ.1.le⟩]; ring
  have hmβ : m < β := by
    have : β = m + b / Q := by
      have : b / Q = β - m := by rw [div_eq_iff hQ0]; linarith
      linarith
    rw [this]; have := div_pos hb hQ.1; linarith
  have hbQ : b / Q = β - m := by rw [div_eq_iff hQ0]; linarith
  -- the right derivative gives a linear margin on `(β, β + δ₁)`
  have hslope := hder.limsup_slope_le (show d < d / 2 by linarith)
  rw [show Ioi β \ {β} = Ioi β by ext; simp] at hslope
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hslope
  set v₁ := (β + u) / 2
  have hβv₁ : β < v₁ := by simp only [v₁]; linarith [mem_Ioi.mp hu]
  have hmargin : ∀ p ∈ Ioc β v₁, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤
      1 + d / 2 * (p - β) := by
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
    if good Δ then Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) else rr
  have hRgood : ∀ {Δ}, good Δ → R Δ = Function.update rr k (interceptHull (rr k) (rr k 0 + Δ)) :=
    fun hΔ => ite_eq_left hΔ
  have hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε := by
    intro i ε hε
    filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have h1 := le_interceptHull (c := rr i 0 + Δ) (hc i) hq
      have h2 := interceptHull_le_add (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin (c := rr i 0 + Δ)
        (by linarith [hΔ.1]) hq
      rw [abs_lt]; constructor <;> linarith
    · rw [Function.update_of_ne hik]; simpa using hε
  have hR0 : ∀ Δ i, 0 ≤ R Δ i 0 := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact (h0 i).trans (le_interceptHull (hc i) ⟨le_rfl, zero_le_one⟩)
      · rw [Function.update_of_ne hik]; exact h0 i
    · simp only [R, ite_eq_right hΔ]; exact h0 i
  have hRr : ∀ Δ i, ConcaveOn ℝ (Icc 0 1) (R Δ i) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]; exact concaveOn_interceptHull (hc i)
      · rw [Function.update_of_ne hik]; exact hr i
    · simp only [R, ite_eq_right hΔ]; exact hr i
  have hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · rw [hik, Function.update_self]
        exact continuousOn_interceptHull (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hQ
          (by linarith [hΔ.1]) (hint hΔ)
      · rw [Function.update_of_ne hik]; exact hc i
    · simp only [R, ite_eq_right hΔ]; exact hc i
  have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₁ →
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (R Δ i)) ≤ 1 := by
    filter_upwards [hgood] with Δ hΔ p hp hpv
    rw [hRgood hΔ]
    rcases le_or_gt p β with hpβ | hpβ
    · -- prices up to `β`: unchanged
      refine le_of_eq_of_le ?_ (hfeas p hp)
      rw [expectedAnonymousRevenue_eq, expectedAnonymousRevenue_eq]
      congr 2
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik
        rw [Function.update_self]
        have hsell : Q ≤ sellQuantile (rr i) p := by
          refine le_csSup (bddAbove_sellSet p) ⟨⟨hQ.1.le, hQ.2.le⟩, ?_⟩
          rw [haff Q ⟨hQ.1.le, le_rfl⟩, ← hβQ]
          exact mul_le_mul_of_nonneg_right hpβ hQ.1.le
        exact real_Iio_valueLaw_eq_of_eqOn_Icc (hr i) (hc i) (h0 i) (concaveOn_interceptHull (hc i))
          (continuousOn_interceptHull (hr i) (hc i) (h0 i) ha0 ha1 hmono hlin hQ
            (by linarith [hΔ.1]) (hint hΔ))
          (fun q hq => le_interceptHull (hc i) hq)
          (fun q hq => interceptHull_eq_of_le_supportIntercept (hr i) (hc i) (h0 i) ha0 ha1 hmono
            hlin hQ (hint hΔ) hq) hsell
      · rw [Function.update_of_ne hik]
    · -- prices in `(β, v₁]`: first-order estimate
      have hdiff := receipt_update_sub rr hr hc h0 k (interceptHull (rr k) (rr k 0 + Δ))
        (concaveOn_interceptHull (hc k))
        (continuousOn_interceptHull (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hQ (by linarith [hΔ.1])
          (hint hΔ))
        ((h0 k).trans (le_interceptHull (hc k) ⟨le_rfl, zero_le_one⟩)) p
      have hG := prod_erase_mem rr hc h0 k p
      have hbc : b < rr k 0 + Δ := by rw [hr0]; linarith [hΔ.1]
      set w := p - m
      have hw : b / Q ≤ w := by rw [hbQ]; simp only [w]; linarith
      have hbQpos : 0 < b / Q := div_pos hb hQ.1
      have hwpos : 0 < w := lt_of_lt_of_le hbQpos hw
      have hw0 : w ≠ 0 := hwpos.ne'
      have hwΔ : 0 < w + Δ / Q := by have := div_pos hΔ.1 hQ.1; linarith
      have hwΔ0 : w + Δ / Q ≠ 0 := hwΔ.ne'
      have hsn : sellQuantile (interceptHull (rr k) (rr k 0 + Δ)) p = (b + Δ) / (w + Δ / Q) := by
        rw [sellQuantile_interceptHull_eq_div_of_kink (hr k) hQ haff hb hβQ hkink (hc k) (h0 k) ha0
          ha1 hmono hlin hbc (hcQ hΔ) hpβ, hr0]
        congr 1; simp only [w]; field_simp; ring
      have hso : sellQuantile (rr k) p = b / w :=
        sellQuantile_eq_div_of_kink (hr k) hQ haff hb hβQ hkink (h0 k) hpβ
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
  have hev := eventually_integral_anonymousReceipt_le_one hr hc h0 htail hv₁0
    (fun p hp => hstrict p (lt_of_lt_of_le hβv₁ hp)) hR hRr hR0 hRc hloc
  obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
  refine ⟨rr k 0 + Δ, by linarith [hΔ.1], fun p hp => ?_,
    interceptHull_shape (hr k) (hc k) (h0 k) ha0 ha1 hmono hlin hQ (by linarith [hΔ.1]) (hint hΔ)
      (by linarith [hΔ2 hΔ])⟩
  have := hfΔ p hp
  rwa [hRgood hΔ] at this


/-- **The case split of Case I.1.** Let `rr : Fin N → ℝ → ℝ` be curves concave and continuous on
`[0, 1]` with `rr i 0 ≥ 0`, and write `F(p) = ∫ v, anonymousReceipt p v ∂Measure.pi (fun i =>
valueLaw (rr i))`. Suppose buyer `k` has the Lemma 2 shape with `0 < a < 1` (monotone on `[0,
a]`, linear `(rr k a) * (1 - q) / (1 - a)` on `[a, 1]`) and `rr k 0 < rr k a`, and sells at `β >
1` (`0 < sellQuantile (rr k) β`). If `F ≤ 1` on `(1, ∞)`, `F < 1` on `(β, ∞)`, and `∑ i, rr i 0
< 1`, then either there exists `c > rr k 0` whose intercept hull `interceptHull (rr k) c`
preserves `F ≤ 1` on `(1, ∞)` and the Lemma 2 curve properties, or there exists `m : ℝ` such
that `(valueLaw (rr k)).real (Iio p) = 1 - rr k 0 / (p - m)` for every `p > β`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, §4.3, Case I.1 and Definition 2. -/
theorem exists_interceptHull_feasible_or_tail {N : ℕ} {rr : Fin N → ℝ → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hmono : MonotoneOn (rr k) (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, rr k q = rr k a * (1 - q) / (1 - a)) (hra : rr k 0 < rr k a) {β : ℝ}
    (hβ : 1 < β) (hQ0 : 0 < sellQuantile (rr k) β)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) ≤ 1)
    (hstrict : ∀ p > β, ∫ v, anonymousReceipt p v ∂Measure.pi (fun i => valueLaw (rr i)) < 1)
    (htail : ∑ i, rr i 0 < 1) :
    (∃ c > rr k 0, (∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi
        (fun i => valueLaw (Function.update rr k (interceptHull (rr k) c) i)) ≤ 1) ∧
      ConcaveOn ℝ (Icc 0 1) (interceptHull (rr k) c) ∧
      ContinuousOn (interceptHull (rr k) c) (Icc 0 1) ∧ 0 ≤ interceptHull (rr k) c 0 ∧
      MonotoneOn (interceptHull (rr k) c) (Icc 0 a) ∧
      ∀ q ∈ Icc a 1, interceptHull (rr k) c q = interceptHull (rr k) c a * (1 - q) / (1 - a)) ∨
    ∃ m, ∀ p > β, (valueLaw (rr k)).real (Iio p) = 1 - rr k 0 / (p - m) := by
  set Q := sellQuantile (rr k) β
  have hQmem := sellQuantile_mem (hc k) (h0 k) β
  by_cases haff : ∃ m, ∀ q ∈ Icc 0 Q, rr k q = rr k 0 + m * q
  · obtain ⟨m, hm⟩ := haff
    right
    refine ⟨m, fun p hp => ?_⟩
    rw [valueLaw_real_Iio (hr k) (hc k) (h0 k)]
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
        have h1 : rr k Q = 0 := by rw [hQ1', hlin 1 ⟨ha1.le, le_rfl⟩]; ring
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
      (sellQuantile_eq_div_of_affine (hc k) (h0 k) rfl hQ0 hm hβQ (h0 k) hp)
  · left
    obtain ⟨q₀, hq₀, hint⟩ := exists_supportIntercept_gt (hr k) (hc k) hQ0 hQmem.1.2 haff
    have hq₀1 : q₀ ∈ Ioo (0 : ℝ) 1 := ⟨hq₀.1, lt_of_lt_of_le hq₀.2 hQmem.1.2⟩
    have hβv := lt_price_of_supportIntercept_pos (hr k) hq₀1 hq₀.2 hQmem.1.2 hQmem.2
      (lt_of_le_of_lt (h0 k) hint)
    exact exists_interceptHull_feasible hr hc h0 ha0 ha1 hmono hlin hq₀1 hint hra hβ hβv hfeas
      hstrict htail

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
