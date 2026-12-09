/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.MainLemma4Threshold
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.BuyerPotential
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NearOptimality

@[expose] public section

/-! # Lemma 30 of Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763), in curve form

For a concave, continuous revenue curve `r` with `r 0 ≥ 0`, `r 1 ≥ 0`, a price `p > 0` and
`s = Pr[value ≥ p] = sellQuantile r p < 1`:

`∫_p^∞ (1 - D(x)) dx ≤ p · s/(1 - s)` (`lemma30`),

where `D = virtualCDF r` (the paper's `p (1 - F(p))/F(p)` with `F(p) = Pr[value < p] = 1 - s`).
Proof: by the checked Main Lemma 4 at threshold `p` (`integral_virtualTail_threshold`), the
integral is `r(q) - p q - r(0)` with `q = virtualQuantile r p`. If `q ≤ s` (`< 1`), concavity on
`[q, 1]` and `r(1) ≥ 0` give `(1 - s) r(q) ≤ (1 - q) r(s) = (1 - q) p s ≤ p s`. If `q > s`, then
`q` is not in the sale set: `r(q) < p q`.

`log (1 + p s/(1 - s))` is exactly the buyer's potential at `p` (`log_one_add_tailBudget`), so the
budgets `a_i = tailBudget (rr i) p` satisfy `∑ log (1 + a_i) ≤ R(p)` by (C2) in curve form.
`tail_budgets` packages the premises of `preprocessing_loss_le` at a price `p`, with instances at
`p = 2` (`tail_budgets_two`) and `p = u* = R⁻¹(ε)` (`tail_budgets_uStar`).

The premise `s < 1` is necessary in Lean: for `r(q) = 3q` at `p = 2`, `s = 1`, the totalized
budget `2 · 1/0` is `0`, but the tail integral is `1`.
-/

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant

variable {r : ℝ → ℝ}

/-- The tail budget `p · s/(1 - s)` at price `p`. -/
noncomputable def tailBudget (r : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * (sellQuantile r p / (1 - sellQuantile r p))

/-- For any curve `r : ℝ → ℝ` and real `p`, `Real.log (1 + tailBudget r p) = buyerPot r p`. -/
theorem log_one_add_tailBudget (r : ℝ → ℝ) (p : ℝ) :
    Real.log (1 + tailBudget r p) = buyerPot r p := by
  simp only [buyerPot, pricingPotential, sub_sub_cancel, tailBudget]

/-- For `r` continuous on `[0, 1]` with `r(0) ≥ 0`, `p ≥ 0` and `sellQuantile r p < 1`, `0 ≤
tailBudget r p`. -/
theorem tailBudget_nonneg (hc : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) {p : ℝ} (hp : 0 ≤ p)
    (hs1 : sellQuantile r p < 1) : 0 ≤ tailBudget r p :=
  mul_nonneg hp (div_nonneg (sellQuantile_mem hc hr0 p).1.1 (by linarith))

/-- The key pointwise bound `r(q) - p q ≤ p s/(1 - s)` at `q = virtualQuantile r p`. -/
theorem virtualTail_value_le (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) {p : ℝ} (hp : 0 < p) (hs1 : sellQuantile r p < 1) :
    r (virtualQuantile r p) - p * virtualQuantile r p ≤ tailBudget r p := by
  set q := virtualQuantile r p with hq_def
  set s := sellQuantile r p with hs_def
  have hq0 : 0 ≤ q := virtualQuantile_nonneg p
  have hq1 : q ≤ 1 := virtualQuantile_le_one p
  have hs0 : 0 ≤ s := (sellQuantile_mem hc hr0 p).1.1
  have hrs : r s = p * s := (mul_sellQuantile_eq hc hr0 hs1).symm
  have hbud0 : 0 ≤ tailBudget r p := tailBudget_nonneg hc hr0 hp.le hs1
  rcases le_or_gt q s with hqs | hqs
  · have h1q : 0 < 1 - q := by linarith
    have hne : 1 - q ≠ 0 := h1q.ne'
    set A := (1 - s) / (1 - q) with hA_def
    set B := (s - q) / (1 - q) with hB_def
    have hA0 : 0 ≤ A := div_nonneg (by linarith) h1q.le
    have hB0 : 0 ≤ B := div_nonneg (by linarith) h1q.le
    have hAB : A + B = 1 := by
      rw [hA_def, hB_def, ← add_div, show 1 - s + (s - q) = 1 - q by ring, div_self hne]
    have hpt : A * q + B * 1 = s := by
      rw [hA_def, hB_def, div_mul_eq_mul_div, mul_one, ← add_div, div_eq_iff hne]
      ring
    have hcomb := hr.2 ⟨hq0, hq1⟩ ⟨zero_le_one, le_rfl⟩ hA0 hB0 hAB
    simp only [smul_eq_mul] at hcomb
    rw [hpt, hrs] at hcomb
    have hA : A * (1 - q) = 1 - s := div_mul_cancel₀ (1 - s) hne
    have hB : B * (1 - q) = s - q := div_mul_cancel₀ (s - q) hne
    have e1 : A * r q * (1 - q) = (1 - s) * r q := by rw [mul_right_comm, hA]
    have e2 : B * r 1 * (1 - q) = (s - q) * r 1 := by rw [mul_right_comm, hB]
    have h3 := mul_le_mul_of_nonneg_right hcomb h1q.le
    rw [add_mul, e1, e2] at h3
    have h4 : (1 - s) * r q ≤ p * s := by
      nlinarith [mul_nonneg (sub_nonneg.2 hqs) hr1, mul_nonneg (mul_nonneg hp.le hs0) hq0]
    have h5 : r q ≤ p * s / (1 - s) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h6 : tailBudget r p = p * s / (1 - s) := by rw [tailBudget, mul_div_assoc]
    rw [h6]
    linarith [mul_nonneg hp.le hq0]
  · have hlt : r q < p * q := by
      by_contra hge
      push Not at hge
      have : q ≤ s := le_csSup (bddAbove_sellSet p) ⟨⟨hq0, hq1⟩, hge⟩
      linarith
    linarith

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `r(1) ≥ 0`, `p > 0`, and
`sellQuantile r p < 1`, `x ↦ (virtualLaw r).real (Ici x)` is integrable on `(p, ∞)` and `∫ x in
Ioi p, (virtualLaw r).real (Ici x) ≤ tailBudget r p`. -/
theorem lemma30_tail (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) {p : ℝ} (hp : 0 < p) (hs1 : sellQuantile r p < 1) :
    IntegrableOn (fun x => (virtualLaw r).real (Ici x)) (Ioi p) ∧
      ∫ x in Ioi p, (virtualLaw r).real (Ici x) ≤ tailBudget r p := by
  obtain ⟨hint, hid⟩ := integral_virtualTail_threshold hr hc hp
  refine ⟨hint, ?_⟩
  have := virtualTail_value_le hr hc hr0 hr1 hp hs1
  linarith

/-- For `r` concave on `[0, 1]` and any `x`, `1 - virtualCDF r x = (virtualLaw r).real (Ici x)`. -/
theorem one_sub_virtualCDF (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    1 - virtualCDF r x = (virtualLaw r).real (Ici x) := by
  unfold virtualCDF
  rw [virtualLaw_real_Iio hr x, virtualLaw_real_Ici hr x]
  ring

/-- For `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0`, `r(1) ≥ 0`, `p > 0`, and
`sellQuantile r p < 1`, `x ↦ 1 - virtualCDF r x` is integrable on `(p, ∞)` and `∫ x in Ioi p, (1
- virtualCDF r x) ≤ tailBudget r p`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Appendix C, Lemma 30. -/
theorem lemma30 (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) {p : ℝ} (hp : 0 < p) (hs1 : sellQuantile r p < 1) :
    IntegrableOn (fun x => 1 - virtualCDF r x) (Ioi p) ∧
      ∫ x in Ioi p, (1 - virtualCDF r x) ≤ tailBudget r p := by
  have heq : (fun x => 1 - virtualCDF r x) = fun x => (virtualLaw r).real (Ici x) :=
    funext (one_sub_virtualCDF hr)
  rw [heq]
  exact lemma30_tail hr hc hr0 hr1 hp hs1

/-- For `r` concave on `[0, 1]` and any `x`, `virtualCDF r x ∈ [0, 1]`. -/
theorem virtualCDF_mem (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    virtualCDF r x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨virtualCDF_nonneg r x, ?_⟩
  unfold virtualCDF
  rw [virtualLaw_real_Iio hr x]
  linarith [virtualQuantile_nonneg (r := r) x]

/-! ### The tail budgets of a family -/

/-- For a finite set `t`, curves `rr i` (`i ∈ t`) concave and continuous on `[0, 1]` with `rr i
0 ≥ 0`, `rr i 1 ≥ 0`, `p > 0`, `sellQuantile (rr i) p < 1`, and `∑ i ∈ t, buyerPot (rr i) p ≤
B`, each `virtualCDF (rr i)` is `[0, 1]`-valued and monotone, `1 - virtualCDF (rr i)` is
integrable on `(p, ∞)` with integral at most `tailBudget (rr i) p`, `0 ≤ tailBudget (rr i) p`,
and `∑ i ∈ t, Real.log (1 + tailBudget (rr i) p) ≤ B`. -/
theorem tail_budgets {ι : Type*} (t : Finset ι) {rr : ι → ℝ → ℝ} {p B : ℝ} (hp : 0 < p)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i ∈ t, ContinuousOn (rr i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ rr i 0) (hr1 : ∀ i ∈ t, 0 ≤ rr i 1)
    (hs1 : ∀ i ∈ t, sellQuantile (rr i) p < 1) (hC2 : ∑ i ∈ t, buyerPot (rr i) p ≤ B) :
    (∀ i ∈ t, ∀ y, virtualCDF (rr i) y ∈ Icc (0 : ℝ) 1) ∧
      (∀ i ∈ t, Monotone (virtualCDF (rr i))) ∧
      (∀ i ∈ t, IntegrableOn (fun y => 1 - virtualCDF (rr i) y) (Ioi p)) ∧
      (∀ i ∈ t, ∫ y in Ioi p, (1 - virtualCDF (rr i) y) ≤ tailBudget (rr i) p) ∧
      (∀ i ∈ t, 0 ≤ tailBudget (rr i) p) ∧
      ∑ i ∈ t, Real.log (1 + tailBudget (rr i) p) ≤ B := by
  refine ⟨fun i hi y => virtualCDF_mem (hr i hi) y, fun i _ => virtualCDF_monotone _,
    fun i hi => (lemma30 (hr i hi) (hc i hi) (hr0 i hi) (hr1 i hi) hp (hs1 i hi)).1,
    fun i hi => (lemma30 (hr i hi) (hc i hi) (hr0 i hi) (hr1 i hi) hp (hs1 i hi)).2,
    fun i hi => tailBudget_nonneg (hc i hi) (hr0 i hi) hp.le (hs1 i hi), ?_⟩
  simp only [log_one_add_tailBudget]
  exact hC2

/-- For a finite set `t`, curves `rr i` (`i ∈ t`) concave and continuous on `[0, 1]` with `rr i
0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) 2 < 1`, and `∑ i ∈ t, buyerPot (rr i) x ≤ R x` for `x
> 1`, each `1 - virtualCDF (rr i)` is integrable on `(2, ∞)` with integral at most `tailBudget
(rr i) 2`, `0 ≤ tailBudget (rr i) 2`, and `∑ i ∈ t, Real.log (1 + tailBudget (rr i) 2) ≤ R 2`. -/
theorem tail_budgets_two {ι : Type*} (t : Finset ι) {rr : ι → ℝ → ℝ}
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i ∈ t, ContinuousOn (rr i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ rr i 0) (hr1 : ∀ i ∈ t, 0 ≤ rr i 1)
    (hs1 : ∀ i ∈ t, sellQuantile (rr i) 2 < 1)
    (hC2 : ∀ x, 1 < x → ∑ i ∈ t, buyerPot (rr i) x ≤ R x) :
    (∀ i ∈ t, IntegrableOn (fun y => 1 - virtualCDF (rr i) y) (Ioi 2)) ∧
      (∀ i ∈ t, ∫ y in Ioi 2, (1 - virtualCDF (rr i) y) ≤ tailBudget (rr i) 2) ∧
      (∀ i ∈ t, 0 ≤ tailBudget (rr i) 2) ∧
      ∑ i ∈ t, Real.log (1 + tailBudget (rr i) 2) ≤ R 2 :=
  (tail_budgets t two_pos hr hc hr0 hr1 hs1 (hC2 2 one_lt_two)).2.2

/-- For `ε > 0`, a finite set `t`, curves `rr i` (`i ∈ t`) concave and continuous on `[0, 1]`
with `rr i 0 ≥ 0`, `rr i 1 ≥ 0`, `sellQuantile (rr i) (Rinv ε) < 1`, and `∑ i ∈ t, buyerPot (rr
i) x ≤ R x` for `x > 1`, each `1 - virtualCDF (rr i)` is integrable on `(Rinv ε, ∞)` with
integral at most `tailBudget (rr i) (Rinv ε)`, `0 ≤ tailBudget (rr i) (Rinv ε)`, and `∑ i ∈ t,
Real.log (1 + tailBudget (rr i) (Rinv ε)) ≤ ε`. -/
theorem tail_budgets_uStar {ι : Type*} (t : Finset ι) {rr : ι → ℝ → ℝ} {ε : ℝ} (hε0 : 0 < ε)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (rr i)) (hc : ∀ i ∈ t, ContinuousOn (rr i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ rr i 0) (hr1 : ∀ i ∈ t, 0 ≤ rr i 1)
    (hs1 : ∀ i ∈ t, sellQuantile (rr i) (Rinv ε) < 1)
    (hC2 : ∀ x, 1 < x → ∑ i ∈ t, buyerPot (rr i) x ≤ R x) :
    (∀ i ∈ t, IntegrableOn (fun y => 1 - virtualCDF (rr i) y) (Ioi (Rinv ε))) ∧
      (∀ i ∈ t, ∫ y in Ioi (Rinv ε), (1 - virtualCDF (rr i) y) ≤ tailBudget (rr i) (Rinv ε)) ∧
      (∀ i ∈ t, 0 ≤ tailBudget (rr i) (Rinv ε)) ∧
      ∑ i ∈ t, Real.log (1 + tailBudget (rr i) (Rinv ε)) ≤ ε := by
  have hu := one_lt_Rinv hε0
  have h := hC2 (Rinv ε) hu
  rw [R_Rinv hε0] at h
  exact (tail_budgets t (by linarith) hr hc hr0 hr1 hs1 h).2.2

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
