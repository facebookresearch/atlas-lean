/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ThresholdChordPricing

@[expose] public section

/-!
# Sequential posted pricing versus anonymous pricing: basic objects

Single item, independent buyers with nonnegative values. A buyer with value law `μ`
accepts a price `p` iff its value is at least `p` (buying at equality). Jin, Lu, Tang and Xiao
(§2.1–2.2) take independent value laws, triangular parameters `v ≥ 0`, `0 ≤ q ≤ 1` and
nonnegative posted prices. The formulas below are defined for all measures, lists and real
inputs; they are probabilities and expected revenues on that domain, and for unrestricted inputs
that interpretation is not guaranteed. Some of it survives outside the source's model: for
independent probability laws, `anonymousRevenue μ p` is the expected receipt at every real price,
so with at least one buyer, a negative price accepted with probability one earns that price.

* `acceptProb μ p = μ.real (Ici p)` and `refuseProb μ p = μ.real (Iio p)`: the real values
  (`ENNReal.toReal`) of the masses of the upper tail and of the strict lower tail; an infinite
  mass gives `0`, not its size. For a probability law they are the probabilities of accepting
  and refusing `p`; refusal is the strict lower tail because a tie accepts.
* `anonymousRevenue μ p = p * (1 - ∏ i, refuseProb (μ i) p)`: for independent probability laws,
  the expected revenue of the common price `p`.
* `seqRevenue`: the revenue formula of a sequential posted-price mechanism that visits the
  buyers of a duplicate-free list in order, each with a personal price; the first buyer who
  accepts pays its price. The formula is `∑ₖ pₖ sₖ ∏_{j<k} (1 - sⱼ)` with `sₖ` the acceptance
  probability. That it equals the expected receipt of the library mechanism
  `sequentialPostedPrice` under independent probability laws is a separate theorem,
  `sequentialPostedPriceRevenue_eq_seqRevenue`, of a later companion module on the library
  benchmarks; this file only uses the formula.
* `IsRegularLaw`: the revenue curve `u ↦ u * quantilePrice μ u` is concave on `(0, 1]`, where
  `quantilePrice μ u` is the largest price that sells with probability at least `u`.
  This is raw concavity of the pricing curve, with no ironing.
* `triRefuse v q p`: for `v ≥ 0` and `0 ≤ q ≤ 1`, the probability that a buyer with the
  triangular law `TRI(v, q)` refuses the price `p`.

The main result of this file is the triangular dominance behind the reduction of
Jin, Lu, Tang and Xiao (Lemma 2 of *Tight revenue gaps among simple mechanisms*):
a regular law refuses each price at most as often as the triangular law with the same
acceptance probability at a fixed price `v`.
-/

open MeasureTheory Set Filter

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

export MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
  (acceptProb quantilePrice revenueCurve IsRegular)

/-- The real number `μ.real (Iio p) = (μ (Iio p)).toReal`. For a probability law it is the
probability of refusing the price `p` (a tie accepts). For a general measure it is the real value
of the mass of values strictly below `p`, not necessarily a probability (twice the point mass at
`0` gives `2` at `p = 1`), and it is `0` when that mass is infinite, since `toReal ∞ = 0`. -/
noncomputable def refuseProb (μ : Measure ℝ) (p : ℝ) : ℝ := μ.real (Iio p)

/-- The anonymous revenue formula `p (1 - ∏ᵢ μᵢ(Iio p))`. When the values are independent with
probability laws `μ` it is the expected revenue of offering the common price `p` (a tie buys), at
every real `p`. With at least one buyer, a negative price that everyone accepts earns that price.
With no buyers the receipt is `0`. Jin, Lu, Tang and Xiao (§2.2) post only nonnegative prices.
For general measures it is only this formula. -/
noncomputable def anonymousRevenue {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) (p : ℝ) : ℝ :=
  p * (1 - ∏ i, refuseProb (μ i) p)

/-- On a list of pairs `(pᵢ, sᵢ)`, sum each `pᵢ sᵢ` times the product of earlier `1 - sⱼ`.
This is the expected first payment when each `sᵢ` is the probability of accepting conditional
on reaching that offer, as for distinct independent buyers at fixed prices. A general list of
real pairs need not describe a pricing mechanism. -/
noncomputable def seqRevenueList : List (ℝ × ℝ) → ℝ
  | [] => 0
  | a :: l => a.1 * a.2 + (1 - a.2) * seqRevenueList l

/-- Apply `seqRevenueList` to `order` using the prices `price` and the real values
`acceptProb (μ i) (price i)` of the upper-tail masses, which are acceptance probabilities for
probability laws. A repeated entry contributes again to this formula; the independent-buyer
interpretation uses each buyer at most once. Jin, Lu, Tang and Xiao (§2.2) visit all buyers in a
permutation with nonnegative prices; this formula takes any list of buyers and any real prices. -/
noncomputable def seqRevenue {ι : Type*} (μ : ι → Measure ℝ) (order : List ι) (price : ι → ℝ) :
    ℝ :=
  seqRevenueList (order.map fun i => (price i, acceptProb (μ i) (price i)))

/-- A law of a nonnegative value. -/
structure IsValueLaw (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  nonneg : μ (Iio 0) = 0

/-- Regularity: a value law whose revenue curve is concave on `(0, 1]`. -/
structure IsRegularLaw (μ : Measure ℝ) : Prop extends IsValueLaw μ where
  concave : ConcaveOn ℝ (Ioc 0 1) (revenueCurve μ)

/-- The triangular refusal formula: `0` if `p ≤ 0`; otherwise `1` if `p > v`; otherwise
`(1-q)p / ((1-q)p + vq)`. The first case takes precedence, so `triRefuse (-2) q (-1) = 0` for
every `q` although `-1 > -2`. For `v ≥ 0` and `0 ≤ q ≤ 1`, the parameters of Jin, Lu, Tang and
Xiao (§2.1), it is the probability `Pr[b < p]` that a buyer with the triangular law `TRI(v, q)`
refuses the price `p`. For `v > 0` and `0 < q < 1`, the paper gives the closed CDF as
`(1-q)p / ((1-q)p + vq)` on `[0, v)` and `1` from `v` on.
Refusal is the strict lower tail because a tie accepts, so for `v > 0` the value at `p = v`
is `1 - q` (`triRefuse_self`); at `v = 0` the price `0` gives `0` for every `q`, as for the point
mass at `0`. The source posts nonnegative prices; at a negative price the value `0` is still
`Pr[b < p]`, since the values are nonnegative. For other parameters it need not be a probability:
`triRefuse 1 2 1` is `-1`. -/
noncomputable def triRefuse (v q p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else if v < p then 1 else (1 - q) * p / ((1 - q) * p + v * q)

section Laws

variable {μ : Measure ℝ}

lemma refuseProb_nonneg (μ : Measure ℝ) (p : ℝ) : 0 ≤ refuseProb μ p := measureReal_nonneg

lemma refuseProb_le_one [IsProbabilityMeasure μ] (p : ℝ) : refuseProb μ p ≤ 1 :=
  measureReal_le_one

lemma acceptProb_antitone [IsFiniteMeasure μ] : Antitone (acceptProb μ) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)

lemma IsValueLaw.acceptProb_of_nonpos (h : IsValueLaw μ) {p : ℝ} (hp : p ≤ 0) :
    acceptProb μ p = 1 := by
  have := h.isProb
  have h0 : μ.real (Iio p) = 0 := by
    rw [measureReal_def, measure_mono_null (Iio_subset_Iio hp) h.nonneg]; rfl
  linarith [SingleItemPricing.real_Iio_eq_one_sub_acceptProb (μ := μ) p]

lemma IsValueLaw.refuseProb_of_nonpos (h : IsValueLaw μ) {p : ℝ} (hp : p ≤ 0) :
    refuseProb μ p = 0 := by
  have := h.isProb
  rw [refuseProb, SingleItemPricing.real_Iio_eq_one_sub_acceptProb, h.acceptProb_of_nonpos hp]
  ring

lemma le_quantilePrice [IsProbabilityMeasure μ] {u x : ℝ} (hu : 0 < u)
    (hx : u ≤ acceptProb μ x) : x ≤ quantilePrice μ u :=
  le_csSup (SingleItemPricing.bddAbove_setOf_le_acceptProb hu) hx

end Laws

/-- **Triangular dominance.** If `μ` is regular and `q = Pr[b ≥ v]` is its acceptance
probability at a price `v ≥ 0`, then at every real price `p` the refusal probability
`Pr[b < p]` is at most `triRefuse v q p`, the refusal probability of `TRI(v, q)` (here
`0 ≤ q ≤ 1`). The proof of Lemma 2 of Jin, Lu, Tang and Xiao uses this at nonnegative prices,
with `v` a price of an optimal sequential mechanism; here `v` is any nonnegative price, and at
`p ≤ 0` both sides are `0`. -/
theorem IsRegularLaw.refuseProb_le_triRefuse {μ : Measure ℝ} (h : IsRegularLaw μ) {v : ℝ}
    (hv : 0 ≤ v) (p : ℝ) : refuseProb μ p ≤ triRefuse v (acceptProb μ v) p := by
  have := h.isProb
  set q := acceptProb μ v with hq
  have hq0 : 0 ≤ q := SingleItemPricing.acceptProb_nonneg _
  have hq1 : q ≤ 1 := SingleItemPricing.acceptProb_le_one _
  unfold triRefuse
  split_ifs with hp hvp
  · exact (h.refuseProb_of_nonpos hp).le
  · exact refuseProb_le_one _
  push Not at hp hvp
  set s := acceptProb μ p with hs
  have hsq : q ≤ s := acceptProb_antitone hvp
  have hD : 0 < (1 - q) * p + v * q := by
    rcases eq_or_lt_of_le hq1 with h1 | h1
    · rw [h1]; nlinarith
    · nlinarith
  rw [refuseProb, SingleItemPricing.real_Iio_eq_one_sub_acceptProb, ← hs, le_div_iff₀ hD]
  -- it suffices to show `s * D ≥ v * q`
  by_contra hcon
  push Not at hcon
  have hlt : s * ((1 - q) * p + v * q) < v * q := by nlinarith
  have hq0' : 0 < q := by
    rcases eq_or_lt_of_le hq0 with h0 | h0
    · rw [← h0] at hlt; nlinarith [SingleItemPricing.acceptProb_nonneg (μ := μ) p]
    · exact h0
  have hq1' : q < 1 := by
    rcases eq_or_lt_of_le hq1 with h1 | h1
    · rw [h1] at hlt hsq; nlinarith
    · exact h1
  set t := v * q / ((1 - q) * p + v * q) with ht
  have hst : s < t := by rw [ht, lt_div_iff₀ hD]; linarith
  set u := (s + t) / 2 with hu
  have hsu : s < u := by linarith
  have hut : u < t := by linarith
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hD]; nlinarith
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  -- the revenue curve at `u` is at most `u * p`
  have hup : revenueCurve μ u ≤ u * p := by
    unfold revenueCurve
    exact mul_le_mul_of_nonneg_left
      (SingleItemPricing.quantilePrice_le_of_acceptProb_lt h.nonneg hu1 hsu) hu0.le
  -- the revenue curve at `q` is at least `q * v` and at `1` it is nonnegative
  have hqv : q * v ≤ revenueCurve μ q :=
    mul_le_mul_of_nonneg_left (le_quantilePrice hq0' le_rfl) hq0
  have h1 : 0 ≤ revenueCurve μ 1 := by
    unfold revenueCurve
    rw [one_mul]
    exact le_quantilePrice one_pos (by rw [h.acceptProb_of_nonpos le_rfl])
  -- concavity between `q` and `1`
  set θ := (1 - u) / (1 - q) with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : 0 ≤ 1 - θ := by
    rw [hθ, sub_nonneg, div_le_one (by linarith)]; linarith
  have hcomb : θ * q + (1 - θ) * 1 = u := by
    rw [hθ]; field_simp; ring
  have hc := h.concave.2 (x := q) (y := 1) ⟨hq0', hq1⟩ ⟨one_pos, le_rfl⟩ hθ0 hθ1
    (by ring)
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  have key : θ * (q * v) ≤ u * p := by nlinarith
  rw [hθ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at key
  -- `key : (1 - u) * (q * v) ≤ u * p * (1 - q)` contradicts `u < t`
  have : t ≤ u := by
    rw [ht, div_le_iff₀ hD]; nlinarith
  linarith

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
