/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

@[expose] public section

/-! # Odds of the value law of a concave revenue curve

Jin, Lu, Qi, Tang and Xiao (*Tight approximation ratio of anonymous pricing*, arXiv:1811.00763,
§2.3 and Appendix A, Fact 5) describe a value law by its revenue-quantile curve `r`, regular iff
`r` is continuous and concave on `[0, 1]` (unlike raw-concavity regularity on `(0, 1]` alone,
continuity on `[0, 1]` is part of the hypothesis here); the source curve-to-law map is the price
`r(U)/U` at a uniform quantile `U` (`RevenueCurveLaw.valueLaw`). Here the same laws are described
by their odds: with `S(p) = Pr[r(U)/U ≥ p]` (acceptance at equality) and the left CDF
`F(p) = 1 - S(p)`, the odds are `Y(p) = F(p) / (1 - F(p)) = 1/S(p) - 1` on `positiveDomain r`
(where `p > 0` and `S(p) > 0`; where `S(p) = 0`, `odds r p` evaluates to `0` by total division by
zero rather than representing finite odds). The odds characterization is a derived converse not
stated in the cited source.

This file proves: if `r` is continuous and concave on `[0, 1]` with `r(0) ≥ 0`, the odds are
convex, nondecreasing and nonnegative on the prices `p > 0` with `S(p) > 0` (`odds_convexOn`).
Conversely, nonnegative nondecreasing convex odds on `(0, ū)` with a finite positive top `ū > 0`
and `Y(0⁺) = 0` come from such a curve with `r(0) = 0` (`Construction.lean`); without the zero
right-limit `Y(0⁺) = 0`, the converse fails (see the tests).

The proof is the perspective argument: if `p₁ q₁ ≤ r(q₁)` and
`p₂ q₂ ≤ r(q₂)`, the quantile `q` with `1/q = a/q₁ + b/q₂` sells the price `a p₁ + b p₂`, because
`q` is the convex combination of `q₁, q₂` with weights `a q/q₁, b q/q₂`. So `1/S` is convex.
-/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.OddsCurve

open RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- For a curve `r` continuous on `[0, 1]` with `0 ≤ r 0`, the selling quantile `sellQuantile r`
is antitone in the price (`p ≤ p' → sellQuantile r p' ≤ sellQuantile r p`). -/
theorem sellQuantile_antitone (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) :
    Antitone (sellQuantile r) := by
  intro p p' hpp
  have hs := sellQuantile_mem hc h0 p'
  refine le_csSup (bddAbove_sellSet p) ⟨hs.1, ?_⟩
  calc p * sellQuantile r p' ≤ p' * sellQuantile r p' :=
        mul_le_mul_of_nonneg_right hpp hs.1.1
    _ ≤ r (sellQuantile r p') := hs.2

/-- **Perspective inequality for `1 / sellQuantile r`.** For a curve `r` that is concave and
continuous on `[0, 1]` with `0 ≤ r 0`, if `0 < sellQuantile r p₁`, `0 < sellQuantile r p₂`,
`0 ≤ a`, `0 ≤ b`, and `a + b = 1`, then `0 < sellQuantile r (a * p₁ + b * p₂)` and
`1 / sellQuantile r (a * p₁ + b * p₂) ≤ a / sellQuantile r p₁ + b / sellQuantile r p₂`. -/
theorem inv_sellQuantile_le (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) {p₁ p₂ a b : ℝ} (h₁ : 0 < sellQuantile r p₁) (h₂ : 0 < sellQuantile r p₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 < sellQuantile r (a * p₁ + b * p₂) ∧
      1 / sellQuantile r (a * p₁ + b * p₂) ≤ a / sellQuantile r p₁ + b / sellQuantile r p₂ := by
  set q₁ := sellQuantile r p₁
  set q₂ := sellQuantile r p₂
  have hs₁ := sellQuantile_mem hc h0 p₁
  have hs₂ := sellQuantile_mem hc h0 p₂
  set t := a / q₁ + b / q₂ with ht
  have ht1 : 1 ≤ t := by
    have e1 : a ≤ a / q₁ := le_div_self ha h₁ hs₁.1.2
    have e2 : b ≤ b / q₂ := le_div_self hb h₂ hs₂.1.2
    linarith
  have ht0 : 0 < t := by linarith
  set q := 1 / t with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one ht0]; exact ht1
  -- weights
  set μ := a * q / q₁
  set ν := b * q / q₂
  have hμ : 0 ≤ μ := by positivity
  have hν : 0 ≤ ν := by positivity
  have hqt : q * t = 1 := by rw [hq]; field_simp
  have hμν : μ + ν = 1 := by
    have : μ + ν = q * t := by simp only [μ, ν, ht]; ring
    rw [this, hqt]
  have hcomb : μ * q₁ + ν * q₂ = q := by
    simp only [μ, ν]; field_simp; rw [hab]
  have hconc := hr.2 hs₁.1 hs₂.1 hμ hν hμν
  simp only [smul_eq_mul] at hconc
  rw [hcomb] at hconc
  have hmem : q ∈ sellSet r (a * p₁ + b * p₂) := by
    refine ⟨⟨hq0.le, hq1⟩, ?_⟩
    have e : (a * p₁ + b * p₂) * q = μ * (p₁ * q₁) + ν * (p₂ * q₂) := by
      simp only [μ, ν]; field_simp
    rw [e]
    calc μ * (p₁ * q₁) + ν * (p₂ * q₂) ≤ μ * r q₁ + ν * r q₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hs₁.2 hμ) (mul_le_mul_of_nonneg_left hs₂.2 hν)
      _ ≤ r q := hconc
  have hle : q ≤ sellQuantile r (a * p₁ + b * p₂) := le_csSup (bddAbove_sellSet _) hmem
  have hpos : 0 < sellQuantile r (a * p₁ + b * p₂) := lt_of_lt_of_le hq0 hle
  refine ⟨hpos, ?_⟩
  calc 1 / sellQuantile r (a * p₁ + b * p₂) ≤ 1 / q := one_div_le_one_div_of_le hq0 hle
    _ = t := by rw [hq, one_div_one_div]

/-- The odds `Pr[value < p] / Pr[value ≥ p]` of the value law, meaningful as actual odds on
`positiveDomain r` where `Pr[value ≥ p] > 0`; where `Pr[value ≥ p] = 0`, total division by zero
evaluates `odds r p` to `0`. -/
noncomputable def odds (r : ℝ → ℝ) (p : ℝ) : ℝ :=
  (valueLaw r).real (Iio p) / (valueLaw r).real (Ici p)

/-- The prices `p > 0` that sell with positive probability. -/
def positiveDomain (r : ℝ → ℝ) : Set ℝ := {p | 0 < p ∧ 0 < (valueLaw r).real (Ici p)}

theorem odds_eq (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0)
    {p : ℝ} (hp : 0 < sellQuantile r p) : odds r p = 1 / sellQuantile r p - 1 := by
  rw [odds, valueLaw_real_Iio hr hc h0, valueLaw_real_Ici hr hc h0]
  field_simp

theorem positiveDomain_eq (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) : positiveDomain r = {p | 0 < p ∧ 0 < sellQuantile r p} := by
  ext p; simp only [positiveDomain, mem_ofPred_eq, valueLaw_real_Ici hr hc h0]

theorem convex_positiveDomain (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) : Convex ℝ (positiveDomain r) := by
  rw [positiveDomain_eq hr hc h0]
  intro x hx y hy a b ha hb hab
  refine ⟨?_, (inv_sellQuantile_le hr hc h0 hx.2 hy.2 ha hb hab).1⟩
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp only [zero_add] at hab; subst hab; simpa using hy.1
  · nlinarith [hx.1, hy.1, mul_pos h hx.1, mul_nonneg hb hy.1.le]

/-- **Forward direction.** For a continuous concave revenue curve with `r(0) ≥ 0`, the odds of its
value law are convex on the prices `p > 0` that sell with positive probability. -/
theorem odds_convexOn (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) : ConvexOn ℝ (positiveDomain r) (odds r) := by
  refine ⟨convex_positiveDomain hr hc h0, fun x hx y hy a b ha hb hab => ?_⟩
  rw [positiveDomain_eq hr hc h0] at hx hy
  obtain ⟨hpos, hle⟩ := inv_sellQuantile_le hr hc h0 hx.2 hy.2 ha hb hab
  simp only [smul_eq_mul]
  rw [odds_eq hr hc h0 hpos, odds_eq hr hc h0 hx.2, odds_eq hr hc h0 hy.2]
  have e : a * (1 / sellQuantile r x - 1) + b * (1 / sellQuantile r y - 1) =
      a / sellQuantile r x + b / sellQuantile r y - 1 := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e]; linarith

/-- For a curve `r` that is concave and continuous on `[0, 1]` with `0 ≤ r 0`, `0 ≤ odds r p`
for every real `p`. -/
theorem odds_nonneg (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (p : ℝ) : 0 ≤ odds r p := by
  rw [odds, valueLaw_real_Iio hr hc h0, valueLaw_real_Ici hr hc h0]
  have hs := sellQuantile_mem hc h0 p
  exact div_nonneg (by linarith [hs.1.2]) hs.1.1

/-- For a curve `r` that is concave and continuous on `[0, 1]` with `0 ≤ r 0`, `odds r` is
nondecreasing on `positiveDomain r`. -/
theorem odds_monotoneOn (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) : MonotoneOn (odds r) (positiveDomain r) := by
  intro x hx y hy hxy
  rw [positiveDomain_eq hr hc h0] at hx hy
  rw [odds_eq hr hc h0 hx.2, odds_eq hr hc h0 hy.2]
  have := sellQuantile_antitone hc h0 hxy
  have : 1 / sellQuantile r x ≤ 1 / sellQuantile r y := one_div_le_one_div_of_le hy.2 this
  linarith

/-- **Forward direction on an open interval `(0, u)`.** If `r` is concave and continuous on
`[0, 1]` with `0 ≤ r 0`, and the left CDF satisfies `(valueLaw r).real (Iio p) < 1` for every
`p ∈ Ioo 0 u`, then `odds r` is convex on `Ioo 0 u`, nondecreasing on `Ioo 0 u`, and equals
`(valueLaw r).real (Iio p) / (1 - (valueLaw r).real (Iio p))` for every `p ∈ Ioo 0 u`. -/
theorem odds_convexOn_Ioo (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) {u : ℝ} (hF : ∀ p ∈ Ioo 0 u, (valueLaw r).real (Iio p) < 1) :
    ConvexOn ℝ (Ioo 0 u) (odds r) ∧ MonotoneOn (odds r) (Ioo 0 u) ∧
      ∀ p ∈ Ioo 0 u, odds r p = (valueLaw r).real (Iio p) / (1 - (valueLaw r).real (Iio p)) := by
  have hsub : Ioo 0 u ⊆ positiveDomain r := fun p hp => by
    refine ⟨hp.1, ?_⟩
    have := hF p hp
    rw [valueLaw_real_Iio hr hc h0] at this
    rw [valueLaw_real_Ici hr hc h0]; linarith
  refine ⟨(odds_convexOn hr hc h0).subset hsub (convex_Ioo 0 u),
    (odds_monotoneOn hr hc h0).mono hsub, fun p _ => ?_⟩
  rw [odds, ← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]

end MathlibExt.GameTheory.MechanismDesign.OddsCurve
