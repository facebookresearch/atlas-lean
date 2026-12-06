/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Anonymous-pricing feasibility of chopping a revenue curve

Consider two independent buyers. The first has the equal-revenue curve `r₀ (1 - q)` with
`r₀ ≥ 0`, so its value is below a price `p > 0` with probability `p / (p + r₀)`
(`sellQuantile_equalRevenue`). The second has a continuous concave curve `r` on `[0, 1]` with
`r(0) ≥ 0`,
nondecreasing on `[0, a]` for some `0 < a < 1`, and linear from `(a, r(a))` to `(1, 0)` on
`[a, 1]`. If `r(a) - r(0) ≤ a (1 + r₀)`, then replacing `r` by `chop r a` (from
`RevenueCurveTransform`) and `r₀` by `r₀ + r(0)` does not lower the product of the two buyers'
probabilities of refusing `p`, at every price `p > 1` (`chop_feasible`). Each refusal
probability is `1 - sellQuantile`, the left CDF of the value (`valueLaw_real_Iio`).

Source: the feasibility analysis in the proof of Lemma 6 (Appendix C.1) of Y. Jin, P. Lu, Q. Qi,
Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing", STOC 2019,
arXiv:1811.00763, which checks constraint (C0) for prices in `(1, ∞)`. There the chop is applied
at the monopoly quantile `a = q_k` under the premise `∂₊r(0) ≤ 1 + r₀(0)`, which implies the
chord condition `r(a) - r(0) ≤ a (1 + r₀)` by concavity. The proof splits on whether the
chopped curve's selling quantile at `p` is below `a`, matching the source's cases
`p > v̄_k` and `p ≤ v̄_k`. Only this two-buyer comparison at prices `p > 1` is proved here: the
inequality can fail for `p < 1` (see the tests), and the comparison of optimal revenues in that
proof is not formalized here. -/

open Set

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- For `b ≥ 0` and `p > 0`, the equal-revenue curve `b (1 - q)` sells the price `p` with
probability `b / (p + b)`, so its value is below `p` with probability `p / (p + b)`. -/
theorem sellQuantile_equalRevenue {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p) :
    sellQuantile (fun q => b * (1 - q)) p = b / (p + b) := by
  have hpb : 0 < p + b := by linarith
  have hset : sellSet (fun q => b * (1 - q)) p = Icc 0 (b / (p + b)) := by
    ext q
    simp only [sellSet, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨⟨hq0, _⟩, h⟩
      exact ⟨hq0, by rw [le_div_iff₀ hpb]; linarith⟩
    · rintro ⟨hq0, h⟩
      rw [le_div_iff₀ hpb] at h
      have hlt : q * (p + b) < 1 * (p + b) := by linarith
      exact ⟨⟨hq0, (lt_of_mul_lt_mul_right hlt hpb.le).le⟩, by linarith⟩
  rw [sellQuantile, hset, csSup_Icc (div_nonneg hb hpb.le)]

variable {r : ℝ → ℝ} {a : ℝ}

/-- Let `r` be continuous and concave on `[0, 1]` with `r(0) ≥ 0`, nondecreasing on `[0, a]`
for some `0 < a < 1`, and equal to `r(a) (1 - q) / (1 - a)` on `[a, 1]`. Let `r₀ ≥ 0` and
`r(a) - r(0) ≤ a (1 + r₀)`. Then for every price `p > 1`,
`p / (p + r₀) · (1 - sellQuantile r p) ≤ p / (p + (r₀ + r(0))) · (1 - sellQuantile (chop r a) p)`:
moving `r(0)` from `r` to the equal-revenue buyer does not lower the product of the two refusal
probabilities at `p`. This is the feasibility half of the proof of Lemma 6 of Jin, Lu, Qi, Tang
and Xiao, arXiv:1811.00763 (Appendix C.1). -/
theorem chop_feasible (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (ha0 : 0 < a) (ha1 : a < 1) (hmono : MonotoneOn r (Icc 0 a))
    (hlin : ∀ q ∈ Icc a 1, r q = r a * (1 - q) / (1 - a)) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hslope : r a - r 0 ≤ a * (1 + r₀)) {p : ℝ} (hp : 1 < p) :
    p / (p + r₀) * (1 - sellQuantile r p) ≤
      p / (p + (r₀ + r 0)) * (1 - sellQuantile (chop r a) p) := by
  have hp0 : 0 < p := by linarith
  have h1a : 0 < 1 - a := by linarith
  have hr1 : r 1 = 0 := by rw [hlin 1 ⟨ha1.le, le_rfl⟩]; ring
  have hRc : r 0 ≤ r a := hmono ⟨le_rfl, ha0.le⟩ ⟨ha0.le, le_rfl⟩ ha0.le
  set c := r 0
  set R := r a
  have hcc := concaveOn_chop hr ha0.le ha1 hmono
  have hcont := continuousOn_chop hc ha0.le ha1.le
  have hch0 : 0 ≤ chop r a 0 := by rw [chop_zero hr ha0.le ha1 hmono]
  set y := sellQuantile (chop r a) p with hy
  have hymem : y ∈ sellSet (chop r a) p := sellQuantile_mem hcont hch0 p
  have hy0 : 0 ≤ y := hymem.1.1
  have hy1 : y ≤ 1 := hymem.1.2
  set s := sellQuantile r p with hs
  have hsmem : s ∈ sellSet r p := sellQuantile_mem hc h0 p
  have hpos : 0 < p + r₀ := by linarith
  have hpos' : 0 < p + (r₀ + c) := by linarith
  rcases lt_or_ge y a with hya | hay
  · -- Case I: the chopped buyer sells below its monopoly quantile.
    have hpy : p * y = r y - c := by
      rw [mul_sellQuantile_eq hcont hch0 (lt_trans hya ha1)]
      exact chop_eq_of_le hr ha0.le ha1 hmono hy0 hya.le
    have hy1' : y < 1 := lt_trans hya ha1
    have hry : 0 ≤ r y := by nlinarith
    have hden : 0 < p * (1 - y) + r y := by nlinarith
    set qs := r y / (p * (1 - y) + r y) with hqs
    have hqs_y : y ≤ qs := by rw [hqs, le_div_iff₀ hden]; nlinarith
    have hqs1 : qs ≤ 1 := by rw [hqs, div_le_one hden]; nlinarith
    have hmem : qs ∈ sellSet r p := by
      refine ⟨⟨hy0.trans hqs_y, hqs1⟩, ?_⟩
      have hchord := chord_le hr (by rw [hr1]) hy0 hy1' hqs_y hqs1
      unfold chord at hchord
      have hne1 : (1 - y) ≠ 0 := (by linarith : (0 : ℝ) < 1 - y).ne'
      have hne2 : p * (1 - y) + r y ≠ 0 := hden.ne'
      have : p * qs = r y * (1 - qs) / (1 - y) := by
        rw [hqs]; field_simp; ring
      linarith
    have hsq : qs ≤ s := le_csSup (bddAbove_sellSet p) hmem
    have h1q : 1 - qs = p * (1 - y) / (p + c) := by
      have : p * (1 - y) + r y = p + c := by linarith
      rw [hqs, this]; field_simp; linarith
    have hpc : 0 < p + c := by linarith
    calc p / (p + r₀) * (1 - s) ≤ p / (p + r₀) * (1 - qs) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = p / (p + r₀) * (p * (1 - y) / (p + c)) := by rw [h1q]
      _ ≤ p / (p + (r₀ + c)) * (1 - y) := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hpos']
          have : 0 ≤ (1 - y) * p := by nlinarith
          nlinarith [mul_nonneg (mul_nonneg hr₀ h0) this]
  · -- Case II: explicit triangular formulas.
    have hy1' : y < 1 := by
      rcases eq_or_lt_of_le hy1 with h | h
      · exfalso
        have := hymem.2
        rw [h, chop_eq_of_ge hr ha0.le ha1 hmono ha1.le le_rfl] at this
        have h2 : (r a - r 0) * (1 - 1) / (1 - a) = 0 := by ring
        rw [h2] at this
        linarith
      · exact h
    have hpy : p * y = (R - c) * (1 - y) / (1 - a) := by
      rw [mul_sellQuantile_eq hcont hch0 hy1']
      exact chop_eq_of_ge hr ha0.le ha1 hmono hay hy1
    -- `chop ≤ r` on `[0, 1]`, so `y ≤ s`
    have hle : ∀ q ∈ Icc (0 : ℝ) 1, chop r a q ≤ r q := by
      intro q hq
      rcases le_total q a with hqa | haq
      · rw [chop_eq_of_le hr ha0.le ha1 hmono hq.1 hqa]; linarith
      · rw [chop_eq_of_ge hr ha0.le ha1 hmono haq hq.2, hlin q ⟨haq, hq.2⟩]
        apply div_le_div_of_nonneg_right _ h1a.le
        nlinarith [hq.2]
    have hys : y ≤ s := sellQuantile_mono hch0 hle p
    have hs1 : s < 1 := by
      rcases eq_or_lt_of_le hsmem.1.2 with h | h
      · exfalso
        have := hsmem.2; rw [h, hr1] at this; linarith
      · exact h
    have hps : p * s = R * (1 - s) / (1 - a) := by
      rw [mul_sellQuantile_eq hc h0 hs1]
      exact hlin s ⟨hay.trans hys, hsmem.1.2⟩
    have hy_eq : 1 - y = (1 - a) * p / ((1 - a) * p + (R - c)) := by
      have hd : 0 < (1 - a) * p + (R - c) := by nlinarith
      rw [eq_div_iff hd.ne']
      field_simp at hpy
      nlinarith
    have hs_eq : 1 - s = (1 - a) * p / ((1 - a) * p + R) := by
      have hd : 0 < (1 - a) * p + R := by nlinarith
      rw [eq_div_iff hd.ne']
      field_simp at hps
      nlinarith
    rw [hy_eq, hs_eq]
    have hd1 : 0 < (1 - a) * p + R := by nlinarith
    have hd2 : 0 < (1 - a) * p + (R - c) := by nlinarith
    rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    -- reduces to `c (R - c - r₀ - a p) ≤ 0`
    have key : c * (R - c - r₀ - a * p) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos h0
      nlinarith [mul_nonneg hr₀ h1a.le]
    have hpa : 0 ≤ p * ((1 - a) * p) := by positivity
    nlinarith [mul_nonneg hpa (neg_nonneg.mpr key)]

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
