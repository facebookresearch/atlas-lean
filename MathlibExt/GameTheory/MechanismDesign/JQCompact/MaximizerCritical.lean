/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQCompact.MaximizerDerivative
public import MathlibExt.GameTheory.MechanismDesign.ValueLawRevenueCurve
public import MathlibExt.GameTheory.MechanismDesign.JQAux.CriticalLaw
public import MathlibExt.GameTheory.MechanismDesign.JQAux.Lemma12Law
public import MathlibExt.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit

@[expose] public section

/-! # Conditions for the special buyer's endpoint revenue at a capped maximizer to exceed `1/√3`

The family of `JQCompact.Chop` with base curves of the shape of Lemma 2 and a special buyer of
endpoint revenue `r₀ ≥ 0`; `x` is a capped lexicographic maximizer (`IsLexMax`, with (C0) at every
finite price `p > 1`). At the maximizer the special buyer's endpoint revenue is `r₀ + ∑ dᵢ`, and the
endpoint revenue of buyer `i` is `gᵢ(0)`, `gᵢ = hullChop rᵢ aᵢ cᵢ dᵢ`.

* `inv_sqrt_three_lt_of_isLexMax` (Case I.2 of Lemma 7): if the endpoint revenues sum to strictly
  less than `1`, `(r₀ + ∑ dᵢ) + ∑ᵢ gᵢ(0) < 1`, and some buyer is strictly below its cap, then
  `1/√3 < r₀ + ∑ dᵢ`. The instance `chopLaws x` meets every hypothesis of Lemma 11 for value laws
  (`JQAux.inv_sqrt_three_lt_of_critical_receipt`): the finite binding price
  (`exists_binding_price_of_isLexMax`), the tail form of the sellers (`sellers_of_isLexMax`), the
  zero right derivative (`hasDerivWithinAt_zero_of_isLexMax`), Lemma 6 (`exists_lt_chord_of_lt`)
  and, through `ValueLawRevenueCurve`, raw regularity, the raw revenue curves on `(0, 1]` and
  their right limits at `0`. None of these is assumed.
* `inv_sqrt_three_lt_of_isLexMax_of_sum_eq_one` (Case II of Lemma 7): if the endpoint revenues
  sum to exactly `1`, then `1/√3 < r₀ + ∑ dᵢ`, by Lemma 12 for value laws
  (`JQAux.inv_sqrt_three_lt_of_receipt_le_one`), which uses only (C0) and Lemma 6.
* `endpoint_sum_le_one_of_mem_chopCapped`: at every capped feasible parameter the endpoint
  revenues sum to at most `1`: the receipt tends to that sum as the price tends to infinity
  (Lemma 10 for value laws, `tendsto_integral_anonymousReceipt_atTop`) and is at most `1` at every
  finite price `p > 1`. So Cases I.2 and II exhaust the maximizer once some buyer is below its cap.
* `inv_sqrt_three_lt_of_isLexMax_of_exists_lt_cap`: at the maximizer, if some buyer is strictly
  below its cap, then `1/√3 < r₀ + ∑ dᵢ` (Case I.2 or Case II, by the endpoint sum).
* `inv_sqrt_three_lt_of_isLexMax_of_one_lt`: if `1 < r₀ + ∑ᵢ rᵢ(aᵢ)` (the caps cannot all be
  reached), then `1/√3 < r₀ + ∑ dᵢ` at every capped lexicographic maximizer; no hypothesis on the
  maximizer remains.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3 (proof of Lemma 7, Cases I.2 and II), Lemmas 11
and 12.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.JQCompact

variable {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}

section Common

variable (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
  (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
  (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
  (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
  (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x)
include hr hc h0 ha hmono hlin hr₀ hmax

/-- The laws of the maximizer in the raw vocabulary of Lemmas 11 and 12. -/
private lemma raw_facts :
    (0 ≤ r₀ + ∑ i, (x i).2) ∧
    (∀ p > 0, (chopLaws r a r₀ x 0 : Measure ℝ).real (Iio p) = p / (p + (r₀ + ∑ i, (x i).2))) ∧
    (∀ i : Fin n, (chopLaws r a r₀ x i.succ : Measure ℝ) (Iio 0) = 0) ∧
    (∀ i : Fin n, IsRegular (chopLaws r a r₀ x i.succ : Measure ℝ)) ∧
    (∀ i : Fin n, limitAtZero (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ)) =
      hullChop (r i) (a i) (x i).1 (x i).2 0) ∧
    (∀ i : Fin n, 0 < limitAtZero (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ)) →
      ∃ u ∈ Ioc (0 : ℝ) 1, 1 + (r₀ + ∑ i, (x i).2) <
        (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ) u -
          limitAtZero (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ))) / u) := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  have hb : 0 ≤ r₀ + ∑ i, (x i).2 := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  have hg1 : ∀ i, 0 ≤ hullChop (r i) (a i) (x i).1 (x i).2 1 := fun i => by
    rw [(hsh i).2.2.2.2.2 1 ⟨(ha i).2.le, le_rfl⟩]; simp
  have hrc : ∀ i, EqOn (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ))
      (hullChop (r i) (a i) (x i).1 (x i).2) (Ioc 0 1) := fun i => by
    rw [chopLaws_succ]; exact revenueCurve_valueLaw_eqOn (hsh i).1 (hsh i).2.1 (hsh i).2.2.2.1
  have hlim : ∀ i, limitAtZero (revenueCurve (chopLaws r a r₀ x i.succ : Measure ℝ)) =
      hullChop (r i) (a i) (x i).1 (x i).2 0 := fun i => by
    rw [chopLaws_succ]
    exact limitAtZero_revenueCurve_valueLaw (hsh i).1 (hsh i).2.1 (hsh i).2.2.2.1 (hg1 i)
  refine ⟨hb, fun p hp => ?_, fun i => ?_, fun i => ?_, hlim, fun i hi => ?_⟩
  · rw [chopLaws_zero]; exact valueLaw_real_Iio_mul_one_sub hb hp
  · rw [chopLaws_succ]
    exact valueLaw_Iio_zero (hsh i).1 (hsh i).2.1 (hsh i).2.2.2.1 (hg1 i)
  · rw [chopLaws_succ]; exact isRegular_valueLaw (hsh i).1 (hsh i).2.1 (hsh i).2.2.2.1
  · rw [hlim i] at hi ⊢
    have hdc : (x i).2 < (x i).1 := by rw [(hsh i).2.2.1] at hi; linarith
    obtain ⟨u, hu, hlt⟩ := exists_lt_chord_of_lt hr hc h0 ha hmono hlin hr₀ hmax hdc
    exact ⟨u, hu, by rwa [hrc i hu]⟩

/-- **Special-buyer endpoint bound under strict endpoint slack and an unsaturated buyer.** Let
base curves `r i` be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`,
monotone on `[0, a i]`, and linear `r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥
0`, `IsLexMax r a r₀ x`, strict endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) < 1` (where `g_i
= hullChop (r i) (a i) (x i).1 (x i).2`), and some buyer `k` strictly below its cap (`(x k).1 <
r k (a k)`), we have `1 / √3 < r₀ + ∑ i, (x i).2`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Lemma 11
(critical-price bound, used in Case I.2 of Lemma 7); this capped-maximizer implication is
derived here. -/
theorem inv_sqrt_three_lt_of_isLexMax
    (htail : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 < 1) {k : Fin n}
    (hcap : (x k).1 < r k (a k)) : 1 / √3 < r₀ + ∑ i, (x i).2 := by
  obtain ⟨hb, hF₀, hneg, hreg, -, hL6⟩ := raw_facts hr hc h0 ha hmono hlin hr₀ hmax
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  obtain ⟨β, hβ, h1, hlt⟩ := exists_binding_price_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax
    htail hcap
  have hD := hasDerivWithinAt_zero_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax htail hβ h1 hlt
  refine JQAux.inv_sqrt_three_lt_of_critical_receipt (fun j => (chopLaws r a r₀ x j : Measure ℝ))
    hb hF₀ hneg hreg hL6 hβ h1 (fun i hsell => ?_) hD
  rw [chopLaws_succ] at hsell
  obtain ⟨-, m, hm1, -, ht⟩ := sellers_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax hβ hlt htail
    hsell
  exact ⟨m, hm1, _, (hsh i).2.2.2.1, fun p hp => by rw [chopLaws_succ]; exact ht p hp⟩

/-- **Special-buyer endpoint bound when endpoint revenues sum to one.** Let base curves `r i` be
concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and
linear `r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`, `IsLexMax r a r₀ x`, and
tight endpoint sum `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0) = 1` (where `g_i = hullChop (r i) (a i) (x
i).1 (x i).2`), we have `1 / √3 < r₀ + ∑ i, (x i).2`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Lemma 12
(tight-endpoint bound, used in Case II of Lemma 7); this capped-maximizer implication is derived
here. -/
theorem inv_sqrt_three_lt_of_isLexMax_of_sum_eq_one
    (hsum : (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 = 1) :
    1 / √3 < r₀ + ∑ i, (x i).2 := by
  obtain ⟨hb, hF₀, hneg, hreg, hlim, hL6⟩ := raw_facts hr hc h0 ha hmono hlin hr₀ hmax
  refine JQAux.inv_sqrt_three_lt_of_receipt_le_one (fun j => (chopLaws r a r₀ x j : Measure ℝ))
    hb hF₀ hneg hreg ?_ hL6 (fun p hp => hmax.1.1.2 p hp)
  rw [Finset.sum_congr rfl fun i _ => hlim i]
  exact hsum

end Common

/-- **Endpoint revenue sum of a capped feasible parameter.** Let base curves `r i` be concave
and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and linear
`r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0` and `x ∈ chopCapped r a r₀`,
writing `g_i = hullChop (r i) (a i) (x i).1 (x i).2`, we have `(r₀ + ∑ i, (x i).2) + ∑ i, g_i(0)
≤ 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, Lemma 10 and constraint (C0). -/
theorem endpoint_sum_le_one_of_mem_chopCapped
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hx : x ∈ chopCapped r a r₀) :
    (r₀ + ∑ i, (x i).2) + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 ≤ 1 := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hx.1.1 i).1, (hx.1.1 i).2.1, (hx.1.1 i).2.2, hx.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  set b := r₀ + ∑ i, (x i).2 with hbdef
  have hb : 0 ≤ b := add_nonneg hr₀ (Finset.sum_nonneg fun i _ => (hbox i).2.1)
  set rr : Fin (n + 1) → ℝ → ℝ :=
    Fin.cons (fun q => b * (1 - q)) (fun i => hullChop (r i) (a i) (x i).1 (x i).2) with hrr
  have hrrp : ∀ j, ConcaveOn ℝ (Icc 0 1) (rr j) ∧ ContinuousOn (rr j) (Icc 0 1) ∧
      0 ≤ rr j 0 ∧ 0 ≤ rr j 1 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hrr, Fin.cons_zero]
      exact ⟨concaveOn_mul_one_sub b, by fun_prop, by simpa using hb, by simp⟩
    · simp only [hrr, Fin.cons_succ]
      refine ⟨(hsh i).1, (hsh i).2.1, (hsh i).2.2.2.1, ?_⟩
      rw [(hsh i).2.2.2.2.2 1 ⟨(ha i).2.le, le_rfl⟩]; simp
  have hlaw : (fun j => (chopLaws r a r₀ x j : Measure ℝ)) = fun j => valueLaw (rr j) := by
    funext j
    refine Fin.cases rfl (fun i => rfl) j
  have hlim := tendsto_integral_anonymousReceipt_atTop (fun j => valueLaw (rr j))
    (fun j => valueLaw_Iio_zero (hrrp j).1 (hrrp j).2.1 (hrrp j).2.2.1 (hrrp j).2.2.2)
    (fun j => isRegular_valueLaw (hrrp j).1 (hrrp j).2.1 (hrrp j).2.2.1)
  have hsum : ∑ j, limitAtZero (revenueCurve (valueLaw (rr j))) =
      b + ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 := by
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [limitAtZero_revenueCurve_valueLaw (hrrp 0).1 (hrrp 0).2.1 (hrrp 0).2.2.1
        (hrrp 0).2.2.2]
      simp [hrr]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [limitAtZero_revenueCurve_valueLaw (hrrp i.succ).1 (hrrp i.succ).2.1
        (hrrp i.succ).2.2.1 (hrrp i.succ).2.2.2]
      simp [hrr]
  rw [hsum] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 1] with p hp
  have := hx.1.2 p hp
  rwa [hlaw] at this

/-- **Special-buyer endpoint bound given any buyer below cap.** Let base curves `r i` be concave
and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`, monotone on `[0, a i]`, and linear
`r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥ 0`, `IsLexMax r a r₀ x`, and some
buyer `k` strictly below its cap (`(x k).1 < r k (a k)`), we have `1 / √3 < r₀ + ∑ i, (x i).2`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Lemmas 11 and 12 (used
in Cases I.2 and II of Lemma 7); this capped-maximizer implication is derived here. -/
theorem inv_sqrt_three_lt_of_isLexMax_of_exists_lt_cap
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) {x : Fin n → ℝ × ℝ} (hmax : IsLexMax r a r₀ x) {k : Fin n}
    (hcap : (x k).1 < r k (a k)) : 1 / √3 < r₀ + ∑ i, (x i).2 := by
  rcases lt_or_eq_of_le (endpoint_sum_le_one_of_mem_chopCapped hr hc h0 ha hmono hlin hr₀
    hmax.1) with hlt | heq
  · exact inv_sqrt_three_lt_of_isLexMax hr hc h0 ha hmono hlin hr₀ hmax hlt hcap
  · exact inv_sqrt_three_lt_of_isLexMax_of_sum_eq_one hr hc h0 ha hmono hlin hr₀ hmax heq

/-- **Special-buyer endpoint bound when initial special revenue plus ordinary caps exceed one.**
Let base curves `r i` be concave and continuous on `[0, 1]` with `r i 0 ≥ 0`, `a i ∈ (0, 1)`,
monotone on `[0, a i]`, and linear `r i (a i) * (1 - q) / (1 - a i)` on `[a i, 1]`. Given `r₀ ≥
0`, `1 < r₀ + ∑ i, r i (a i)`, and `IsLexMax r a r₀ x`, we have `1 / √3 < r₀ + ∑ i, (x i).2`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3, Lemmas 11 and 12 (steps
toward Lemma 7); this capped-maximizer implication for a fixed family is derived here. -/
theorem inv_sqrt_three_lt_of_isLexMax_of_one_lt
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hr₀ : 0 ≤ r₀) (hcaps : 1 < r₀ + ∑ i, r i (a i)) {x : Fin n → ℝ × ℝ}
    (hmax : IsLexMax r a r₀ x) : 1 / √3 < r₀ + ∑ i, (x i).2 := by
  have hbox : ∀ i, r i 0 ≤ (x i).1 ∧ 0 ≤ (x i).2 ∧ (x i).2 ≤ (x i).1 ∧ (x i).1 ≤ r i (a i) :=
    fun i => ⟨(hmax.1.1.1 i).1, (hmax.1.1.1 i).2.1, (hmax.1.1.1 i).2.2, hmax.1.2 i⟩
  have hsh := fun i => hullChop_shape (hr i) (hc i) (h0 i) (ha i).1 (ha i).2 (hmono i) (hlin i)
    (hbox i).1 (hbox i).2.2.2 (hbox i).2.2.1
  have hle := endpoint_sum_le_one_of_mem_chopCapped hr hc h0 ha hmono hlin hr₀ hmax.1
  have hg0 : ∑ i, hullChop (r i) (a i) (x i).1 (x i).2 0 = ∑ i, ((x i).1 - (x i).2) :=
    Finset.sum_congr rfl fun i _ => (hsh i).2.2.1
  rw [hg0, Finset.sum_sub_distrib] at hle
  by_contra hno
  have hall : ∀ i, r i (a i) ≤ (x i).1 := by
    intro i
    by_contra h
    exact hno (inv_sqrt_three_lt_of_isLexMax_of_exists_lt_cap hr hc h0 ha hmono hlin hr₀ hmax
      (k := i) (lt_of_not_ge h))
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hall i
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQCompact
