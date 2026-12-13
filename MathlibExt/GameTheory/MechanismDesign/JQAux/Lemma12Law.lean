/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
import MathlibExt.GameTheory.MechanismDesign.JQAux.SpecialBuyerBound

@[expose] public section

/-! # Lemma 12 of Jin, Lu, Qi, Tang and Xiao for value laws

Bidders `0, 1, …, n` have independent values; bidder `i` has a probability law `μ i` on `ℝ`, and
the profile has law `Measure.pi μ`. Bidder `0` is the special buyer: its left CDF is
`(μ 0).real (Iio p) = p / (p + r₀)` at every positive price, as for the curve `r₀ (1 - q)`.
The hypothesis describes only positive prices. At `r₀ = 0` it does not distinguish a point mass
at zero from one at a negative value.
Every other bidder `i` has a law on `[0, ∞)` whose raw revenue curve
`rᵢ(q) = revenueCurve (μ i) q = q · quantilePrice (μ i) q` is concave on `(0, 1]`
(`SingleItemPricing.IsRegular`). Its endpoint is the right limit
`rᵢ(0+) = limitAtZero (revenueCurve (μ i))` (`tendsto_limitAtZero`), not the raw value
`revenueCurve (μ i) 0`, which is `0` by definition.

`inv_sqrt_three_lt_of_receipt_le_one`: if `r₀ ≥ 0`, `r₀ + ∑ᵢ rᵢ(0+) = 1`, every bidder with
`rᵢ(0+) > 0` has a chord `(rᵢ(u) - rᵢ(0+))/u > 1 + r₀` for some `u ∈ (0, 1]`, and the expected
receipt of every anonymous price `p > 1` is at most `1`, then `1/√3 < r₀`.

`limitAtZero_add_chord_mul_le` is the concavity step: the curve lies above its chord from the
endpoint `(0, g(0+))` near `0`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 12 (§4, Case II) and its proof (Appendix C.5).
There the instance is feasible for Program (P0), whose constraint (C0) is `AP(p) ≤ 1` for
`p ∈ (1, ∞]`; `rᵢ(0) = lim_{p→∞} p (1 - Fᵢ(p))` with `rᵢ` continuous and concave on `[0, 1]`
(§2.3); `r₀(q) = r₀(0) (1 - q)`; and the property of Lemma 6 is `∂₊rᵢ(0) > 1 + r₀(0)` for every
`i` with `rᵢ(0) > 0`. The theorem here is stated differently:

* the endpoint is the right limit of the raw curve, and regularity is concavity on `(0, 1]`;
* Lemma 6 is used in chord form: each ordinary buyer with positive endpoint supplies at least
  one chord of slope greater than `1 + r₀`. The theorem assumes neither a finite endpoint
  derivative nor a proved identification with the derivative formulation;
* feasibility is the expected receipt `∫ anonymousReceipt p` under `Measure.pi μ` at every
  `p > 1`, which equals `p (1 - ∏ᵢ (μ i).real (Iio p))` (`expectedAnonymousRevenue_eq`).

The proof follows Appendix C.5. If `r₀ ≤ 1/√3`, then for every bidder with `rᵢ(0+) > 0`
concavity gives `rᵢ(q) ≥ rᵢ(0+) + aᵢ q` on `(0, cᵢ]`, and hence the upper bound
`Fᵢ(p) ≤ 1 - rᵢ(0+)/(p - aᵢ)` for large `p`; this upper bound is the one the proof uses. The
scalar bound `exists_one_lt_receipt_of_le_inv_sqrt_three` then gives a price `p > 1` whose receipt
exceeds `1`.
-/

namespace MathlibExt.GameTheory.MechanismDesign.JQAux

open MeasureTheory Set Filter Topology Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **The chord from the endpoint is below a concave curve.** Let `g` be concave and nonnegative
on `(0, 1]`, so that `g(0+) = limitAtZero g` is its right limit at `0`. For `u ∈ (0, 1]` and
`q ∈ (0, u]`, `g(0+) + (g u - g(0+))/u · q ≤ g q`. The statement does not use `g 0`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix C.5, Figure 10. For each
ordinary buyer with positive intercept, the source chooses a slope `aᵢ` between `1 + r₀(0)`
and the right derivative of `rᵢ` at zero, and a chord ending at `cᵢ` with that slope.
It uses `rᵢ(q) ≥ rᵢ(0) + aᵢ q` for `0 ≤ q ≤ cᵢ`. Here the concave function can have any
assigned value at zero: the intercept is its right limit and `u` is any endpoint in `(0, 1]`. -/
theorem limitAtZero_add_chord_mul_le {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioc (0 : ℝ) 1) g)
    (hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ g x) {u q : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1)
    (hq : q ∈ Ioc 0 u) : limitAtZero g + (g u - limitAtZero g) / u * q ≤ g q := by
  set L := limitAtZero g
  have hu0 := hu.1
  rcases eq_or_lt_of_le hq.2 with hqu | hqu
  · rw [hqu, div_mul_cancel₀ _ hu0.ne']; linarith
  -- the chord from `ε ∈ (0, q)` to `u`, then `ε → 0+`
  set f : ℝ → ℝ := fun e => (u - q) / (u - e) * g e + (q - e) / (u - e) * g u
  have hle : ∀ e ∈ Ioo (0 : ℝ) q, f e ≤ g q := by
    intro e he
    have hue : 0 < u - e := by linarith [he.2]
    have ha : 0 ≤ (u - q) / (u - e) := div_nonneg (by linarith) hue.le
    have hb : 0 ≤ (q - e) / (u - e) := div_nonneg (by linarith [he.2]) hue.le
    have hab : (u - q) / (u - e) + (q - e) / (u - e) = 1 := by field_simp; ring
    have hpt : (u - q) / (u - e) * e + (q - e) / (u - e) * u = q := by field_simp; ring
    have h := hg.2 ⟨he.1, by linarith [he.2, hq.2, hu.2]⟩ hu ha hb hab
    simp only [smul_eq_mul] at h
    rw [hpt] at h
    exact h
  have hlimg := tendsto_limitAtZero hg hnn
  have hcont : ContinuousAt (fun e : ℝ => (u - q) / (u - e)) 0 :=
    (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simp [hu0.ne'])).congr
      (Eventually.of_forall fun _ => rfl)
  have hcont' : ContinuousAt (fun e : ℝ => (q - e) / (u - e)) 0 :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
      (by simp [hu0.ne'])
  have hf : Tendsto f (𝓝[>] 0) (𝓝 ((u - q) / (u - 0) * L + (q - 0) / (u - 0) * g u)) :=
    ((hcont.tendsto.mono_left nhdsWithin_le_nhds).mul hlimg).add
      ((hcont'.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds)
  have hlim : (u - q) / (u - 0) * L + (q - 0) / (u - 0) * g u ≤ g q :=
    le_of_tendsto hf (by
      filter_upwards [Ioo_mem_nhdsGT hq.1] with e he using hle e he)
  have e1 : (u - q) / (u - 0) * L + (q - 0) / (u - 0) * g u = L + (g u - L) / u * q := by
    field_simp; ring
  linarith

/-- **Lemma 12 for value laws** (Jin, Lu, Qi, Tang and Xiao, Appendix C.5). Let bidders
`0, …, n` have independent values with probability laws `μ i`. Let the special buyer `0` have
left CDF `Pr[V₀ < p] = p / (p + r₀)` for `p > 0`, with `r₀ ≥ 0`. Let the ordinary buyers have
laws supported on `[0, ∞)` with raw revenue curves `rᵢ` concave on `(0, 1]`; write `rᵢ(0+)`
for their limits as `q ↓ 0`. Assume
that `r₀` plus the sum of the ordinary buyers’ endpoints is `1`. For each ordinary buyer with
`rᵢ(0+) > 0`, assume the chord version of Lemma 6: some `u ∈ (0, 1]` satisfies
`(rᵢ(u) - rᵢ(0+))/u > 1 + r₀`. If every finite real price `p > 1` earns expected receipt at
most `1` under the product of these laws (ties buy), then `1/√3 < r₀`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 12 and Appendix C.5. In a feasible instance of
(P0), if the endpoint revenues sum to one and each ordinary buyer with `rᵢ(0) > 0` has right
derivative `∂₊rᵢ(0) > 1 + r₀(0)`, the paper concludes `r₀(0) > 1/√3`. Its endpoints are
`rᵢ(0) = lim_{p→∞} p (1 - Fᵢ(p))`; its pricing constraint includes the limiting price at
infinity. The theorem here uses a finite chord for each positive ordinary endpoint and a
receipt cap only at finite real `p > 1`. It does not identify the two sets of hypotheses. -/
theorem inv_sqrt_three_lt_of_receipt_le_one {n : ℕ} (μ : Fin (n + 1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hF₀ : ∀ p > 0, (μ 0).real (Iio p) = p / (p + r₀))
    (h0 : ∀ i : Fin n, μ i.succ (Iio 0) = 0) (hreg : ∀ i : Fin n, IsRegular (μ i.succ))
    (hsum : r₀ + ∑ i : Fin n, limitAtZero (revenueCurve (μ i.succ)) = 1)
    (hL6 : ∀ i : Fin n, 0 < limitAtZero (revenueCurve (μ i.succ)) →
      ∃ u ∈ Ioc (0 : ℝ) 1, 1 + r₀ <
        (revenueCurve (μ i.succ) u - limitAtZero (revenueCurve (μ i.succ))) / u)
    (hfeas : ∀ p > 1, ∫ v, anonymousReceipt p v ∂Measure.pi μ ≤ 1) :
    1 / √3 < r₀ := by
  classical
  by_contra hcon
  push Not at hcon
  -- endpoint values and nonnegativity
  set L : Fin n → ℝ := fun i => limitAtZero (revenueCurve (μ i.succ))
  have hnn : ∀ i : Fin n, ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve (μ i.succ) x := fun i x hx =>
    mul_nonneg hx.1.le (quantilePrice_nonneg (h0 i) hx.1 hx.2)
  have hL0 : ∀ i, 0 ≤ L i := fun i => limitAtZero_nonneg (hreg i) (hnn i)
  -- the bidders with a positive endpoint
  set S := {i : Fin n // 0 < L i}
  set rr : S → ℝ := fun i => L i.1
  have hrr : ∀ i, 0 < rr i := fun i => i.2
  choose c hc hca using fun i : S => hL6 i.1 i.2
  set aa : S → ℝ := fun i => (revenueCurve (μ i.1.succ) (c i) - L i.1) / c i
  have haa : ∀ i, 1 + r₀ < aa i := hca
  have hcq : ∀ i : S, ∀ q ∈ Ioc 0 (c i), rr i + aa i * q ≤ revenueCurve (μ i.1.succ) q :=
    fun i q hq => by
      have := limitAtZero_add_chord_mul_le (hreg i.1) (hnn i.1) (hc i) hq
      simp only [rr, aa, L] at this ⊢
      linarith
  have hsumS : r₀ + ∑ i : S, rr i = 1 := by
    rw [← hsum]
    congr 1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i : Fin n => 0 < L i) L]
    have hz : ∑ i : {i : Fin n // ¬ 0 < L i}, L i.1 = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.1 i.2) (hL0 i.1)
    rw [hz, add_zero]
  -- a large price earning more than `1`
  obtain ⟨P, hP, hbig⟩ := exists_one_lt_receipt_of_le_inv_sqrt_three ⟨hr₀, hcon⟩ haa hrr hsumS
  set T : ℝ := P + 1 + ∑ i : S, (aa i + rr i / c i)
  have hT0 : ∀ i : S, 0 ≤ aa i + rr i / c i := fun i =>
    add_nonneg (by linarith [haa i]) (div_nonneg (hrr i).le (hc i).1.le)
  have hTsum : 0 ≤ ∑ i : S, (aa i + rr i / c i) :=
    Finset.sum_nonneg fun j _ => hT0 j
  have hTi : ∀ i : S, aa i + rr i / c i ≤ ∑ j : S, (aa j + rr j / c j) := fun i =>
    Finset.single_le_sum (f := fun j : S => aa j + rr j / c j) (fun j _ => hT0 j)
      (Finset.mem_univ i)
  obtain ⟨hlt, hgt⟩ := hbig T (by simp only [T]; linarith)
  have hT : 0 < T := by simp only [T]; linarith
  have hT1 : 1 < T := by simp only [T]; linarith
  -- each bidder of `S` refuses `T` with probability at most `1 - rᵢ(0+)/(T - aᵢ)`
  have hbound : ∀ i : S, (μ i.1.succ).real (Iio T) ≤ 1 - rr i / (T - aa i) := by
    intro i
    have hTa : 0 < T - aa i := by linarith [hlt i, hrr i]
    set q := rr i / (T - aa i)
    have hq0 : 0 < q := div_pos (hrr i) hTa
    have hqc : q ≤ c i := by
      rw [div_le_iff₀ hTa]
      have h2 : rr i / c i + aa i ≤ T := by have := hTi i; simp only [T]; linarith
      rw [div_add' _ _ _ (hc i).1.ne', div_le_iff₀ (hc i).1] at h2
      nlinarith [(hc i).1]
    have hq1 : q ≤ 1 := hqc.trans (hc i).2
    have hprice : T ≤ quantilePrice (μ i.1.succ) q := by
      have h1 : rr i + aa i * q ≤ q * quantilePrice (μ i.1.succ) q := hcq i q ⟨hq0, hqc⟩
      have e : rr i + aa i * q = q * T := by simp only [q]; field_simp; ring
      rw [e] at h1
      exact le_of_mul_le_mul_left h1 hq0
    have hacc := (le_quantilePrice_iff (h0 i.1) ⟨hq0, hq1⟩).1 hprice
    rw [real_Iio_eq_one_sub_acceptProb]
    linarith
  -- the receipt at `T` exceeds `1`
  have hprod : ∏ i : Fin (n + 1), (μ i).real (Iio T) ≤
      T / (T + r₀) * ∏ i : S, (1 - rr i / (T - aa i)) := by
    rw [Fin.prod_univ_succ, hF₀ T hT]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hT.le (by linarith))
    calc ∏ i : Fin n, (μ i.succ).real (Iio T)
        = (∏ i : S, (μ i.1.succ).real (Iio T)) *
            ∏ i : {i : Fin n // ¬ 0 < L i}, (μ i.1.succ).real (Iio T) :=
          (Fintype.prod_subtype_mul_prod_subtype _ _).symm
      _ ≤ (∏ i : S, (1 - rr i / (T - aa i))) * 1 := by
          refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg)
            fun i _ => hbound i) (Finset.prod_le_one₀ (fun i _ => measureReal_nonneg)
              fun i _ => measureReal_le_one) (Finset.prod_nonneg fun i _ => measureReal_nonneg) ?_
          exact Finset.prod_nonneg fun i _ => measureReal_nonneg.trans (hbound i)
      _ = ∏ i : S, (1 - rr i / (T - aa i)) := mul_one _
  have hrec := hfeas T hT1
  rw [expectedAnonymousRevenue_eq] at hrec
  have := mul_le_mul_of_nonneg_left (sub_le_sub_left hprod 1) hT.le
  linarith

end MathlibExt.GameTheory.MechanismDesign.JQAux
