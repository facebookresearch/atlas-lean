/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.MultiBuyerSelection
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.DiminishLink

/-! # Actual buyers in the multi-buyer selection

For an actual buyer (a concave continuous revenue curve `r` with its value law), the potential at
price `p` is `buyerPot r p = Ψ(p, F(p))` with the left CDF `F = 1 - s`, `s = sellQuantile r`.

* `antitoneOn_buyerPot`: `buyerPot r` is nonincreasing above the monopoly price `v`. This needs only
  concavity and the maximizer `s(v)` with `s(v) < 1`: `Ψ(p) = ln (1 + r(s(p))/(1 - s(p)))`, where
  `r ∘ s` and `1/(1 - s)` are both nonincreasing above `v` (no convexity of the odds, no strict
  monopoly).
* `buyerPotC r v`, the potential clamped at `v`, is nonincreasing on `ℝ` (`antitone_buyerPotC`) and
  vanishes above the buyer's price cap (`buyerPotC_eq_zero`): these are the hypotheses of
  `multiBuyer_selection`.
* `lemma20_E1_nonjump`: (E1) for one buyer outside the jump set, with the selection data of
  `multiBuyer_selection` (`∆_k ≤ Ψ_k` below `ū`, `Ψ_k ≤ ∆_k` above `ū`, `∆_k = Ψ_k(ū)`, `∆_k > 0`)
  in place of the hypotheses `hsel`, `hbeyond` and `hubUo` of `lemma20_E1_step_lower`
  (`ū ≤ Uₒ` follows from `∆_k > 0`, Lemma 16.1).

Buyers in the jump set (an atom at `ū`) are not covered here: there `Ψ_k(ū) ≤ ∆_k` can fail and the
link at `p = ū` needs the left limit of the odds.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant
open OddsCurve (odds)

variable {r : ℝ → ℝ}

/-- `buyerPot r p` is `pricingPotential (fun _ => 1 - sellQuantile r p) p`, the single-buyer
potential `log (1 + p * sellQuantile r p / (1 - sellQuantile r p))` at price `p`. -/
noncomputable def buyerPot (r : ℝ → ℝ) (p : ℝ) : ℝ :=
  pricingPotential (fun _ => 1 - sellQuantile r p) p

/-- `buyerPotC r v p` is `buyerPot r (max p v)`, the potential of curve `r` clamped at `v`. -/
noncomputable def buyerPotC (r : ℝ → ℝ) (v p : ℝ) : ℝ := buyerPot r (max p v)

/-- A concave curve is nondecreasing up to a maximizer. -/
theorem le_of_le_maximizer (hr : ConcaveOn ℝ (Icc 0 1) r) {q x y : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hmax : ∀ z ∈ Icc (0 : ℝ) 1, r z ≤ r q)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hyq : y ≤ q) : r x ≤ r y := by
  have h := hr.min_le_of_mem_Icc (show x ∈ Icc (0 : ℝ) 1 from ⟨hx, hxy.trans (hyq.trans hq.2)⟩)
    hq (show y ∈ Icc x q from ⟨hxy, hyq⟩)
  rwa [min_eq_left (hmax x ⟨hx, (hxy.trans hyq).trans hq.2⟩)] at h

/-- **The potential of an actual buyer is nonincreasing above its monopoly price.** -/
theorem antitoneOn_buyerPot (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {v : ℝ} (hv : 0 < v) (hs1 : sellQuantile r v < 1)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v)) :
    AntitoneOn (buyerPot r) (Ici v) := by
  intro p1 hp1 p2 _hp2 h12
  have hp1' : v ≤ p1 := hp1
  have hs1v : sellQuantile r p1 ≤ sellQuantile r v := sellQuantile_antitone hr0 hp1'
  have hs21 : sellQuantile r p2 ≤ sellQuantile r p1 := sellQuantile_antitone hr0 h12
  have hs1lt : sellQuantile r p1 < 1 := hs1v.trans_lt hs1
  have hs2lt : sellQuantile r p2 < 1 := hs21.trans_lt hs1lt
  have hs10 : 0 ≤ sellQuantile r p1 := (sellQuantile_mem hc hr0 p1).1.1
  have hs20 : 0 ≤ sellQuantile r p2 := (sellQuantile_mem hc hr0 p2).1.1
  have hp10 : 0 < p1 := hv.trans_le hp1'
  have hp20 : 0 < p2 := hp10.trans_le h12
  have he1 : p1 * sellQuantile r p1 = r (sellQuantile r p1) := mul_sellQuantile_eq hc hr0 hs1lt
  have he2 : p2 * sellQuantile r p2 = r (sellQuantile r p2) := mul_sellQuantile_eq hc hr0 hs2lt
  have hrr : r (sellQuantile r p2) ≤ r (sellQuantile r p1) :=
    le_of_le_maximizer hr (sellQuantile_mem hc hr0 v).1 hmax hs20 hs21 hs1v
  have hr1 : 0 ≤ r (sellQuantile r p1) := by rw [← he1]; exact mul_nonneg hp10.le hs10
  have hg : p2 * (sellQuantile r p2 / (1 - sellQuantile r p2)) ≤
      p1 * (sellQuantile r p1 / (1 - sellQuantile r p1)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, he1, he2,
      div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hrr (by linarith : (0 : ℝ) ≤ 1 - sellQuantile r p1),
      mul_le_mul_of_nonneg_left hs21 hr1]
  have hg0 : 0 ≤ p2 * (sellQuantile r p2 / (1 - sellQuantile r p2)) :=
    mul_nonneg hp20.le (div_nonneg hs20 (by linarith))
  change buyerPot r p2 ≤ buyerPot r p1
  simp only [buyerPot, pricingPotential, sub_sub_cancel]
  exact Real.log_le_log (by linarith) (by linarith)

/-- The clamped potential is nonincreasing on `ℝ`. -/
theorem antitone_buyerPotC {v : ℝ} (h : AntitoneOn (buyerPot r) (Ici v)) :
    Antitone (buyerPotC r v) := fun x y hxy =>
  h (show v ≤ max x v from le_max_right x v) (show v ≤ max y v from le_max_right y v)
    (max_le_max hxy le_rfl)

/-- The potential vanishes above the price cap. -/
theorem buyerPot_eq_zero (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {U p : ℝ} (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ U * x) (hp : U < p) :
    buyerPot r p = 0 := by
  have h := valueLaw_real_Iio_eq_one_of_le hr hc hr0 hcap hp
  rw [valueLaw_real_Iio hr hc hr0] at h
  have hs : sellQuantile r p = 0 := by linarith
  rw [buyerPot, hs, sub_zero, pricingPotential_const_one]

/-- The clamped potential vanishes above the price cap. -/
theorem buyerPotC_eq_zero (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {U v p : ℝ} (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ U * x) (hp : U < p) :
    buyerPotC r v p = 0 :=
  buyerPot_eq_zero hr hc hr0 hcap (hp.trans_le (le_max_left p v))

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `q ≥ 0`, `0 < sellQuantile r q <
1`, and `d ≤ buyerPot r q`, we have `1 ≤ Real.exp (-d) * (1 + q / odds r q)`. -/
theorem sel_of_le_buyerPot (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) {q d : ℝ} (hq : 0 ≤ q) (hs0 : 0 < sellQuantile r q)
    (hs1 : sellQuantile r q < 1) (h : d ≤ buyerPot r q) :
    1 ≤ Real.exp (-d) * (1 + q / odds r q) := by
  have h1s : (0 : ℝ) < 1 - sellQuantile r q := by linarith
  have hodds : q / odds r q = q * (sellQuantile r q / (1 - sellQuantile r q)) := by
    rw [OddsCurve.odds_eq hr hc hr0 hs0,
      show (1 : ℝ) / sellQuantile r q - 1 = (1 - sellQuantile r q) / sellQuantile r q by
        rw [eq_div_iff hs0.ne', sub_mul, one_div_mul_cancel hs0.ne', one_mul],
      div_div_eq_mul_div]
    exact mul_div_assoc q (sellQuantile r q) (1 - sellQuantile r q)
  rw [hodds]
  simp only [buyerPot, pricingPotential, sub_sub_cancel] at h
  have hX : 0 < 1 + q * (sellQuantile r q / (1 - sellQuantile r q)) := by
    have : 0 ≤ q * (sellQuantile r q / (1 - sellQuantile r q)) :=
      mul_nonneg hq (div_nonneg hs0.le h1s.le)
    linarith
  have he := Real.exp_le_exp.2 h
  rw [Real.exp_log hX] at he
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos d), one_mul]
  exact he

/-- Given iteration parameters `1 < vs ≤ v ≤ γs`, `1 < γ' < γ ≤ γs`, `R γ' = R γ + D`, `0 < D ≤
Ds = (vs - 1) / (3 * γs^2) * κ * δs`, `0 < δs ≤ 1 / 2`, `0 < κ ≤ 1`, other buyers `ρ i` with
`virtualCDF (ρ i) 1 = 1 - qo i` and `qo i ≤ qs i ≤ 1` for `i ∈ s` and `κ ≤ ∏ i ∈ s, (1 - qs i)`,
old buyer `r` concave and continuous on `[0, 1]` with `r(0) = 0`, price cap `r(x) ≤ Uo * x`,
maximizer `sellQuantile r v`, `1 ≤ rightSlope r u` for `u ∈ (0, sellQuantile r v)`, `rightSlope
r ≤ γ` on `(0, 1)`, `(valueLaw r).real (Iio p) < 1` for `p ∈ (0, Uo)`, `lam > 0`, `odds r p = p
/ lam` on `(0, v]`, `p / (1 + odds r p) < v / (1 + v / lam)` for `p ∈ (v, Uo)`, `v < ub`, `ub ≤
γ`, `Uo ≤ γ'`, selection `D ≤ buyerPotC r v q` for `q < ub` and `buyerPotC r v p ≤ D` for `p >
ub` (with `D = buyerPotC r v ub`), and slack `R γ + log (1 + p * sellQuantile r p / (1 -
sellQuantile r p)) ≤ R p - δs` for `p ∈ [v, Uo]`, concludes `∫ x in γ'..γ, (exp (-Q x) - exp (-Q
γ')) ≤ ∫ x in 1..γ, (∏ i ∈ s, virtualCDF (ρ i) x) * (virtualCDF r x * exp (-Q γ) - virtualCDF
(diminishCurve r D ub) x * exp (-Q γ'))`. -/
theorem lemma20_E1_nonjump {ι : Type*} (s : Finset ι) (ρ : ι → ℝ → ℝ) {qo qs : ι → ℝ}
    {κ γs Ds δs vs γ γ' D v lam Uo ub : ℝ}
    (hvs : 1 < vs) (hvv : vs ≤ v) (hvγs : v ≤ γs) (hγ' : 1 < γ') (hγ'γ : γ' < γ)
    (hγ : γ ≤ γs) (hR : R γ' = R γ + D) (hDpos : 0 < D) (hDs : D ≤ Ds) (hδ0 : 0 < δs)
    (hδ1 : δs ≤ 1 / 2) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hDs_def : Ds = (vs - 1) / (3 * γs ^ 2) * κ * δs)
    (hslack : R γ + Real.log (1 + v * sellQuantile r v / (1 - sellQuantile r v)) ≤ R v - δs)
    (hρ1 : ∀ i ∈ s, virtualCDF (ρ i) 1 = 1 - qo i)
    (hqos : ∀ i ∈ s, qo i ≤ qs i) (hqs1 : ∀ i ∈ s, qs i ≤ 1) (hκ : κ ≤ ∏ i ∈ s, (1 - qs i))
    (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (hr0 : r 0 = 0)
    (hcap : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ Uo * x)
    (hmax : ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ r (sellQuantile r v))
    (hC1 : ∀ u ∈ Ioo 0 (sellQuantile r v), 1 ≤ rightSlope r u)
    (htop : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope r u ≤ γ)
    (hv1 : 1 < v) (hvub : v < ub) (hubγ : ub ≤ γ) (hlam : 0 < lam)
    (hF : ∀ p ∈ Ioo 0 Uo, (valueLaw r).real (Iio p) < 1)
    (hlin : ∀ p ∈ Ioc 0 v, odds r p = p / lam)
    (hrev : ∀ p ∈ Ioo v Uo, p / (1 + odds r p) < v / (1 + v / lam))
    (hshare_sel : ∀ q, q < ub → D ≤ buyerPotC r v q)
    (hshare_beyond : ∀ p, ub < p → buyerPotC r v p ≤ D)
    (hshare_eq : D = buyerPotC r v ub)
    (hslackAll : ∀ p ∈ Icc v Uo, R γ + Real.log (1 + p * (1 - (1 - sellQuantile r p)) /
      (1 - sellQuantile r p)) ≤ R p - δs)
    (hUoγ' : Uo ≤ γ') :
    ∫ x in γ'..γ, (Real.exp (-Q x) - Real.exp (-Q γ')) ≤
      ∫ x in (1 : ℝ)..γ, (∏ i ∈ s, virtualCDF (ρ i) x) *
        (virtualCDF r x * Real.exp (-Q γ) -
          virtualCDF (diminishCurve r D ub) x * Real.exp (-Q γ')) := by
  have hv0 : 0 < v := by linarith
  have hr0le : 0 ≤ r 0 := hr0.ge
  -- Lemma 16.1: a positive share forces `ū ≤ Uₒ`
  have hubUo : ub ≤ Uo := by
    by_contra hlt
    push Not at hlt
    have hq := hshare_sel ((Uo + ub) / 2) (by linarith)
    rw [buyerPotC_eq_zero hr hc hr0le hcap (by linarith : Uo < (Uo + ub) / 2)] at hq
    linarith
  have hvUo : v < Uo := hvub.trans_le hubUo
  -- the old monopoly quantile is below `1`
  have hsv1 : sellQuantile r v < 1 := by
    have hY := (OddsCurve.odds_convexOn_Ioo hr hc hr0le hF).2.2 v ⟨hv0, hvUo⟩
    rw [hlin v ⟨hv0, le_rfl⟩, valueLaw_real_Iio hr hc hr0le] at hY
    by_contra hge
    push Not at hge
    have h1 : sellQuantile r v = 1 := le_antisymm (sellQuantile_mem hc hr0le v).1.2 hge
    rw [h1, sub_self, zero_div] at hY
    have : 0 < v / lam := div_pos hv0 hlam
    linarith
  have hsel : ∀ q ∈ Ico v ub, 1 ≤ Real.exp (-D) * (1 + q / odds r q) := by
    intro q hq
    have hq0 : 0 < q := hv0.trans_le hq.1
    have hFq := hF q ⟨hq0, hq.2.trans_le hubUo⟩
    rw [valueLaw_real_Iio hr hc hr0le] at hFq
    have hs1q : sellQuantile r q < 1 :=
      (sellQuantile_antitone (r := r) hr0le hq.1).trans_lt hsv1
    have h := hshare_sel q hq.2
    rw [buyerPotC, max_eq_left hq.1] at h
    exact sel_of_le_buyerPot hr hc hr0le hq0.le (by linarith) hs1q h
  have hbeyond : ∀ p ∈ Icc ub Uo, pricingPotential (fun _ => 1 - sellQuantile r p) p ≤ D := by
    intro p hp
    have hvp : v ≤ p := hvub.le.trans hp.1
    rcases eq_or_lt_of_le hp.1 with heq | hlt
    · rw [← heq, hshare_eq, buyerPotC, max_eq_left hvub.le]
      exact le_rfl
    · have h := hshare_beyond p hlt
      rw [buyerPotC, max_eq_left hvp] at h
      exact h
  exact lemma20_E1_step_lower s ρ hvs hvv hvγs hγ' hγ'γ hγ hR hDpos.le hDs hδ0 hδ1 hκ0 hκ1
    hDs_def hslack hρ1 hqos hqs1 hκ hr hc hr0 hcap hmax hC1 htop hv1 hvub hubUo hubγ hlam hF hlin
    hrev hsel hbeyond hslackAll hUoγ'

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
