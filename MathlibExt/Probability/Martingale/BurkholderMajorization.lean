/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import MathlibExt.Probability.Martingale.BurkholderBellman

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderMajorization

open Set MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.BeurlingAhlfors (pstar)
open MathlibExt.Probability.Martingale.BurkholderBellman

/-!
# Burkholder's function majorizes `|y|^p - (p* - 1)^p |x|^p`

We prove `BurkholderMajorizes p` for every `p > 1`, i.e.
`|y|^p - (p* - 1)^p |x|^p ≤ u_p(x, y)`, the first of the two named properties left open in
`MathlibExt.Probability.Martingale.BurkholderBellman`.

## Proof

Write `β = p* - 1 ≥ 1`. By homogeneity it suffices to treat `(|x|, |y|)` on the segment
`|x| + |y| = (1 + β)/k`; with `u = k|y|`, `v = k|x|`, `z = u - β` we have `v = 1 - z`,
`z ∈ [-β, 1]`, and the claim becomes `0 ≤ burkholderGap p β z`, where

`burkholderGap p β z = p (β^{p-1} + β^p) z - (β + z)^p + β^p (1 - z)^p`.

The gap vanishes to first order at `z = 0`; its derivative is
`p (m(0) - m(z))` with `m(z) = (β + z)^{p-1} + β^p (1 - z)^{p-1}`. On each of `[-β, 0]`
and `[0, 1]` the derivative is "nonnegative, then nonpositive" (`m` is convex for `p ≥ 2`,
concave for `p ≤ 2`, and Bernoulli's inequality gives the tangent comparison at `0`), so the
gap is at least the minimum of its values at the endpoints (`single_crossing`). The endpoint
values are nonnegative by Bernoulli's inequality (`p ≥ 2`) and by the weighted AM-GM
inequality (`p < 2`).
-/

/-! ## A single-crossing lemma -/

/-- If `G` is continuous on `[u, v]`, differentiable inside with derivative `g`, and `g` never
returns to positive values once it has been negative, then `G` is nonnegative on `[u, v]` as
soon as it is nonnegative at both endpoints. -/
theorem single_crossing {G g : ℝ → ℝ} {u v : ℝ} (hc : ContinuousOn G (Icc u v))
    (hd : ∀ z ∈ Ioo u v, HasDerivAt G (g z) z)
    (hsc : ∀ y z, u < y → y < z → z < v → g y < 0 → g z ≤ 0)
    (hu : 0 ≤ G u) (hv : 0 ≤ G v) : ∀ x ∈ Icc u v, 0 ≤ G x := by
  intro x hx
  by_cases h : ∀ y ∈ Ioo u x, 0 ≤ g y
  · have hmono : MonotoneOn G (Icc u x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc u x)
        (hc.mono (Icc_subset_Icc_right hx.2)) (fun z hz => ?_) (fun z hz => ?_)
      · rw [interior_Icc] at hz
        exact (hd z ⟨hz.1, hz.2.trans_le hx.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hz
        exact h z hz
    exact hu.trans (hmono ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1)
  · push Not at h
    obtain ⟨y, hy, hgy⟩ := h
    have hanti : AntitoneOn G (Icc x v) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc x v)
        (hc.mono (Icc_subset_Icc_left hx.1)) (fun z hz => ?_) (fun z hz => ?_)
      · rw [interior_Icc] at hz
        exact (hd z ⟨hx.1.trans_lt hz.1, hz.2⟩).hasDerivWithinAt
      · rw [interior_Icc] at hz
        exact hsc y z hy.1 (hy.2.trans hz.1) hz.2 hgy
    exact hv.trans (hanti ⟨le_rfl, hx.2⟩ ⟨hx.2, le_rfl⟩ hx.2)

/-! ## The one-variable gap -/

/-- The one-variable form of the majorization gap. -/
noncomputable def burkholderGap (p β z : ℝ) : ℝ :=
  p * (β ^ (p - 1) + β ^ p) * z - (β + z) ^ p + β ^ p * (1 - z) ^ p

/-- The derivative profile `m(z) = (β + z)^{p-1} + β^p (1 - z)^{p-1}`. -/
noncomputable def burkholderSlope (p β z : ℝ) : ℝ :=
  (β + z) ^ (p - 1) + β ^ p * (1 - z) ^ (p - 1)

theorem burkholderSlope_zero (p β : ℝ) : burkholderSlope p β 0 = β ^ (p - 1) + β ^ p := by
  simp [burkholderSlope]

theorem burkholderGap_zero {p : ℝ} (β : ℝ) : burkholderGap p β 0 = 0 := by
  simp [burkholderGap]

theorem continuous_burkholderGap {p : ℝ} (hp : 0 ≤ p) (β : ℝ) :
    Continuous (burkholderGap p β) := by
  unfold burkholderGap
  have h := Real.continuous_rpow_const hp
  exact ((continuous_const.mul continuous_id).sub
    (h.comp (continuous_const.add continuous_id))).add
    (continuous_const.mul (h.comp (continuous_const.sub continuous_id)))

theorem hasDerivAt_burkholderGap {p β z : ℝ} (hz : z ∈ Ioo (-β) 1) :
    HasDerivAt (burkholderGap p β)
      (p * (burkholderSlope p β 0 - burkholderSlope p β z)) z := by
  have h1 : HasDerivAt (fun z => (β + z) ^ p) (1 * p * (β + z) ^ (p - 1)) z :=
    ((hasDerivAt_id z).const_add β).rpow_const (Or.inl (by simp; linarith [hz.1]))
  have h2 : HasDerivAt (fun z => (1 - z) ^ p) (-1 * p * (1 - z) ^ (p - 1)) z :=
    ((hasDerivAt_id z).const_sub 1).rpow_const (Or.inl (by simp; linarith [hz.2]))
  have h0 : HasDerivAt (fun z => p * (β ^ (p - 1) + β ^ p) * z) (p * (β ^ (p - 1) + β ^ p)) z :=
    by simpa using (hasDerivAt_id z).const_mul (p * (β ^ (p - 1) + β ^ p))
  have := (h0.sub h1).add (h2.const_mul (β ^ p))
  convert this using 1
  · funext w; simp only [burkholderGap, Pi.add_apply, Pi.sub_apply]
  · rw [burkholderSlope_zero, burkholderSlope]; ring

/-! ## Tangent comparisons at `z = 0` (Bernoulli) -/

/-- For `p ≥ 2` the profile on `[-β, 0]` stays above its value at `0`. -/
theorem slope_zero_le_of_two_le {p β z : ℝ} (hp : 2 ≤ p) (hβ : 1 ≤ β)
    (hz : z ∈ Icc (-β) 0) :
    burkholderSlope p β 0 ≤ burkholderSlope p β z := by
  have hβ0 : 0 < β := by linarith
  have hA : 0 < β ^ (p - 1) := Real.rpow_pos_of_pos hβ0 _
  have hb1 : 1 + (p - 1) * (z / β) ≤ (1 + z / β) ^ (p - 1) :=
    one_add_mul_self_le_rpow_one_add (by rw [le_div_iff₀ hβ0]; linarith [hz.1]) (by linarith)
  have hb2 : 1 + (p - 1) * (-z) ≤ (1 + -z) ^ (p - 1) :=
    one_add_mul_self_le_rpow_one_add (by linarith [hz.2]) (by linarith)
  have hsplit : (β + z) ^ (p - 1) = β ^ (p - 1) * (1 + z / β) ^ (p - 1) := by
    have hnn : 0 ≤ 1 + z / β := by
      have : -1 ≤ z / β := by rw [le_div_iff₀ hβ0]; linarith [hz.1]
      linarith
    rw [← Real.mul_rpow hβ0.le hnn, mul_add, mul_div_cancel₀ _ hβ0.ne', mul_one]
  have hβp : β ^ p = β ^ (p - 1) * β := (rpow_sub_one_mul_self hβ0.le (by linarith)).symm
  rw [burkholderSlope_zero, burkholderSlope, hsplit, hβp, show 1 - z = 1 + -z by ring]
  have key : 0 ≤ (p - 1) * (-z) * β ^ (p - 1) * (β - 1 / β) := by
    have : 0 ≤ β - 1 / β := by
      rw [sub_nonneg, div_le_iff₀ hβ0]; nlinarith
    have := hz.2
    apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hA.le) ‹_›
  have e1 := mul_le_mul_of_nonneg_left hb1 hA.le
  have e2 := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hA.le hβ0.le)
  have : β ^ (p - 1) * (1 + (p - 1) * (z / β)) + β ^ (p - 1) * β * (1 + (p - 1) * -z) =
      β ^ (p - 1) + β ^ (p - 1) * β + (p - 1) * (-z) * β ^ (p - 1) * (β - 1 / β) := by
    field_simp; ring
  linarith

/-- For `p ≤ 2` the profile on `[0, 1]` stays below its value at `0`. -/
theorem slope_le_slope_zero_of_le_two {p β z : ℝ} (hp1 : 1 ≤ p) (hp : p ≤ 2) (hβ : 1 ≤ β)
    (hz : z ∈ Icc 0 1) : burkholderSlope p β z ≤ burkholderSlope p β 0 := by
  have hβ0 : 0 < β := by linarith
  have hA : 0 < β ^ (p - 1) := Real.rpow_pos_of_pos hβ0 _
  have hb1 : (1 + z / β) ^ (p - 1) ≤ 1 + (p - 1) * (z / β) :=
    rpow_one_add_le_one_add_mul_self (by
      have := div_nonneg hz.1 hβ0.le; linarith) (by linarith) (by linarith)
  have hb2 : (1 + -z) ^ (p - 1) ≤ 1 + (p - 1) * (-z) :=
    rpow_one_add_le_one_add_mul_self (by linarith [hz.2]) (by linarith) (by linarith)
  have hsplit : (β + z) ^ (p - 1) = β ^ (p - 1) * (1 + z / β) ^ (p - 1) := by
    rw [← Real.mul_rpow hβ0.le (by have := div_nonneg hz.1 hβ0.le; linarith), mul_add,
      mul_div_cancel₀ _ hβ0.ne', mul_one]
  have hβp : β ^ p = β ^ (p - 1) * β := (rpow_sub_one_mul_self hβ0.le (by linarith)).symm
  rw [burkholderSlope_zero, burkholderSlope, hsplit, hβp, show 1 - z = 1 + -z by ring]
  have key : 0 ≤ (p - 1) * z * β ^ (p - 1) * (β - 1 / β) := by
    have : 0 ≤ β - 1 / β := by
      rw [sub_nonneg, div_le_iff₀ hβ0]; nlinarith
    apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hz.1) hA.le) this
  have e1 := mul_le_mul_of_nonneg_left hb1 hA.le
  have e2 := mul_le_mul_of_nonneg_left hb2 (mul_nonneg hA.le hβ0.le)
  have : β ^ (p - 1) * (1 + (p - 1) * (z / β)) + β ^ (p - 1) * β * (1 + (p - 1) * -z) =
      β ^ (p - 1) + β ^ (p - 1) * β - (p - 1) * z * β ^ (p - 1) * (β - 1 / β) := by
    field_simp; ring
  linarith

/-! ## Convexity (`p ≥ 2`) and concavity (`p ≤ 2`) of the profile -/

theorem slope_combo_le {p β t y z : ℝ} (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (-β) 1) (hz : z ∈ Icc (-β) 1) :
    burkholderSlope p β ((1 - t) * y + t * z) ≤
      (1 - t) * burkholderSlope p β y + t * burkholderSlope p β z := by
  have hc := convexOn_rpow (show 1 ≤ p - 1 by linarith)
  have h1 := hc.2 (show β + y ∈ Ici (0 : ℝ) from by simp; linarith [hy.1])
    (show β + z ∈ Ici (0 : ℝ) from by simp; linarith [hz.1])
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
  have h2 := hc.2 (show 1 - y ∈ Ici (0 : ℝ) from by simp; linarith [hy.2])
    (show 1 - z ∈ Ici (0 : ℝ) from by simp; linarith [hz.2])
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : β + ((1 - t) * y + t * z) = (1 - t) * (β + y) + t * (β + z) := by ring
  have e2 : 1 - ((1 - t) * y + t * z) = (1 - t) * (1 - y) + t * (1 - z) := by ring
  have hβp : 0 ≤ β ^ p := Real.rpow_nonneg hβ _
  unfold burkholderSlope
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h2 hβp]

theorem combo_le_slope {p β t y z : ℝ} (hp1 : 1 ≤ p) (hp : p ≤ 2) (hβ : 0 ≤ β)
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (-β) 1) (hz : z ∈ Icc (-β) 1) :
    (1 - t) * burkholderSlope p β y + t * burkholderSlope p β z ≤
      burkholderSlope p β ((1 - t) * y + t * z) := by
  have hc := Real.concaveOn_rpow (show 0 ≤ p - 1 by linarith) (show p - 1 ≤ 1 by linarith)
  have h1 := hc.2 (show β + y ∈ Ici (0 : ℝ) from by simp; linarith [hy.1])
    (show β + z ∈ Ici (0 : ℝ) from by simp; linarith [hz.1])
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
  have h2 := hc.2 (show 1 - y ∈ Ici (0 : ℝ) from by simp; linarith [hy.2])
    (show 1 - z ∈ Ici (0 : ℝ) from by simp; linarith [hz.2])
    (by linarith [ht.2] : 0 ≤ 1 - t) ht.1 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have e1 : β + ((1 - t) * y + t * z) = (1 - t) * (β + y) + t * (β + z) := by ring
  have e2 : 1 - ((1 - t) * y + t * z) = (1 - t) * (1 - y) + t * (1 - z) := by ring
  have hβp : 0 ≤ β ^ p := Real.rpow_nonneg hβ _
  unfold burkholderSlope
  rw [e1, e2]
  nlinarith [mul_le_mul_of_nonneg_left h2 hβp]

/-! ## The constants `β_p` and `α_p` -/

theorem burkholderβ_of_two_le {p : ℝ} (hp : 2 ≤ p) : burkholderβ p = p - 1 := by
  have h : p / (p - 1) ≤ p := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  simp [burkholderβ, pstar, max_eq_left h]

theorem burkholderβ_of_le_two {p : ℝ} (hp1 : 1 < p) (hp : p ≤ 2) :
    burkholderβ p = 1 / (p - 1) := by
  have h : p ≤ p / (p - 1) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hne : p - 1 ≠ 0 := by linarith
  simp only [burkholderβ, pstar, max_eq_right h]
  field_simp
  ring

theorem burkholderα_eq {p : ℝ} (hp : 1 < p) :
    burkholderα p = p * (burkholderβ p / (1 + burkholderβ p)) ^ (p - 1) := by
  have h2 := MathlibExt.Analysis.BeurlingAhlfors.two_le_pstar hp
  have hne : pstar p ≠ 0 := by linarith
  simp only [burkholderα, burkholderβ, add_sub_cancel]
  congr 2
  field_simp

/-! ## Endpoint values -/

theorem burkholderGap_one {p : ℝ} (hp : 0 < p) (β : ℝ) :
    burkholderGap p β 1 = p * (β ^ (p - 1) + β ^ p) - (β + 1) ^ p := by
  simp [burkholderGap, Real.zero_rpow hp.ne']

theorem burkholderGap_neg {p : ℝ} (hp : 0 < p) (β : ℝ) :
    burkholderGap p β (-β) = -(p * (β ^ (p - 1) + β ^ p) * β) + β ^ p * (1 + β) ^ p := by
  simp [burkholderGap, Real.zero_rpow hp.ne']

/-- Endpoint `z = 1` for `p ≥ 2` (Bernoulli): `p^{p-1} ≤ p (p-1)^{p-1}`, i.e. `α_p ≥ 1`. -/
theorem burkholderGap_one_nonneg_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ burkholderGap p (p - 1) 1 := by
  have hp0 : 0 < p := by linarith
  rw [burkholderGap_one hp0, sub_add_cancel]
  have hq : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; linarith
  have hb : 1 + (p - 1) * (-(1 / p)) ≤ (1 + -(1 / p)) ^ (p - 1) :=
    one_add_mul_self_le_rpow_one_add (by rw [neg_le_neg_iff, div_le_one hp0]; linarith)
      (by linarith)
  have hsplit : (p - 1) ^ (p - 1) = p ^ (p - 1) * (1 + -(1 / p)) ^ (p - 1) := by
    rw [← Real.mul_rpow hp0.le (by linarith)]
    congr 1; field_simp; ring
  have hP : 0 < p ^ (p - 1) := Real.rpow_pos_of_pos hp0 _
  have hpp : p ^ p = p ^ (p - 1) * p := (rpow_sub_one_mul_self hp0.le (by linarith)).symm
  have hqq : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) :=
    (rpow_sub_one_mul_self (by linarith) (by linarith)).symm
  have e : 1 + (p - 1) * (-(1 / p)) = 1 / p := by field_simp; ring
  rw [e] at hb
  have h1 : p ^ (p - 1) * (1 / p) ≤ (p - 1) ^ (p - 1) := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_left hb hP.le
  have h2 : p ^ (p - 1) ≤ p * (p - 1) ^ (p - 1) := by
    have := mul_le_mul_of_nonneg_left h1 hp0.le
    rwa [show p * (p ^ (p - 1) * (1 / p)) = p ^ (p - 1) by field_simp] at this
  rw [hpp, hqq]
  nlinarith

/-- Endpoint `z = -β` for `p ≥ 2`: `p^2 ≤ p^p`. -/
theorem burkholderGap_neg_nonneg_of_two_le {p : ℝ} (hp : 2 ≤ p) :
    0 ≤ burkholderGap p (p - 1) (-(p - 1)) := by
  have hp0 : 0 < p := by linarith
  rw [burkholderGap_neg hp0, show 1 + (p - 1) = p by ring]
  have hA : 0 < (p - 1) ^ (p - 1) := Real.rpow_pos_of_pos (by linarith) _
  have hqq : (p - 1) ^ p = (p - 1) ^ (p - 1) * (p - 1) :=
    (rpow_sub_one_mul_self (by linarith) (by linarith)).symm
  have hpp : p ^ 2 ≤ p ^ p := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ p) hp
    rwa [Real.rpow_two] at this
  rw [hqq]
  have : 0 ≤ (p - 1) ^ (p - 1) * (p - 1) * (p ^ p - p ^ 2) :=
    mul_nonneg (mul_nonneg hA.le (by linarith)) (by linarith)
  nlinarith

/-- Endpoint `z = 1` for `1 < p ≤ 2`: `p^{p-1} ≤ p`. -/
theorem burkholderGap_one_nonneg_of_le_two {p : ℝ} (hp1 : 1 < p) (hp : p ≤ 2) :
    0 ≤ burkholderGap p (1 / (p - 1)) 1 := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < p - 1 := by linarith
  set β := 1 / (p - 1) with hβdef
  have hβ0 : 0 < β := by positivity
  rw [burkholderGap_one hp0]
  have hsum : β + 1 = p * β := by rw [hβdef]; field_simp; ring
  have hA : 0 < β ^ (p - 1) := Real.rpow_pos_of_pos hβ0 _
  have hpow : (β + 1) ^ (p - 1) ≤ p * β ^ (p - 1) := by
    rw [hsum, Real.mul_rpow hp0.le hβ0.le]
    have : p ^ (p - 1) ≤ p ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this hA.le
  have h1 : (β + 1) ^ p = (β + 1) ^ (p - 1) * (β + 1) :=
    (rpow_sub_one_mul_self (by linarith) (by linarith)).symm
  have h2 : β ^ p = β ^ (p - 1) * β := (rpow_sub_one_mul_self hβ0.le (by linarith)).symm
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_right hpow (by linarith : (0 : ℝ) ≤ β + 1)]

/-- Endpoint `z = -β` for `1 < p ≤ 2` (weighted AM-GM): `p ≤ (p/(p-1))^{p-1}`. -/
theorem burkholderGap_neg_nonneg_of_le_two {p : ℝ} (hp1 : 1 < p) (hp : p ≤ 2) :
    0 ≤ burkholderGap p (1 / (p - 1)) (-(1 / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < p - 1 := by linarith
  set β := 1 / (p - 1) with hβdef
  have hβ0 : 0 < β := by positivity
  rw [burkholderGap_neg hp0]
  have hsum : 1 + β = p * β := by rw [hβdef]; field_simp; ring
  have hA : 0 < β ^ (p - 1) := Real.rpow_pos_of_pos hβ0 _
  -- weighted AM-GM: (p-1)^(p-1) p^(2-p) ≤ 1
  have hamgm : (p - 1) ^ (p - 1) * p ^ (2 - p) ≤ 1 := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := p - 1) (w₂ := 2 - p) (p₁ := p - 1)
      (p₂ := p) hr.le (by linarith) hr.le hp0.le (by ring)
    nlinarith
  have hβr : β ^ (p - 1) * (p - 1) ^ (p - 1) = 1 := by
    rw [← Real.mul_rpow hβ0.le hr.le, hβdef, one_div_mul_cancel hr.ne', Real.one_rpow]
  have hsplit : p = p ^ (p - 1) * p ^ (2 - p) := by
    rw [← Real.rpow_add hp0, show p - 1 + (2 - p) = 1 by ring, Real.rpow_one]
  have hkey : p ≤ (1 + β) ^ (p - 1) := by
    rw [hsum, Real.mul_rpow hp0.le hβ0.le]
    have hP : 0 < p ^ (p - 1) := Real.rpow_pos_of_pos hp0 _
    have hQ : 0 < p ^ (2 - p) := Real.rpow_pos_of_pos hp0 _
    -- `p = p^(p-1) p^(2-p) ≤ p^(p-1) β^(p-1)`, as `p^(2-p) (p-1)^(p-1) ≤ 1 = (β (p-1))^(p-1)`
    have hle : p ^ (2 - p) ≤ β ^ (p - 1) := by
      have hR : 0 < (p - 1) ^ (p - 1) := Real.rpow_pos_of_pos hr _
      nlinarith
    calc p = p ^ (p - 1) * p ^ (2 - p) := hsplit
      _ ≤ p ^ (p - 1) * β ^ (p - 1) := mul_le_mul_of_nonneg_left hle hP.le
  have h1 : (1 + β) ^ p = (1 + β) ^ (p - 1) * (1 + β) :=
    (rpow_sub_one_mul_self (by linarith) (by linarith)).symm
  have h2 : β ^ p = β ^ (p - 1) * β := (rpow_sub_one_mul_self hβ0.le (by linarith)).symm
  rw [h1, h2]
  have : 0 ≤ β ^ (p - 1) * β * (1 + β) * ((1 + β) ^ (p - 1) - p) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA.le hβ0.le) (by linarith)) (by linarith)
  nlinarith

/-! ## The gap is nonnegative -/

/-- **One-variable form of the majorization**: for `p > 1` and `β = p* - 1`, the gap
`p (β^{p-1} + β^p) z - (β + z)^p + β^p (1 - z)^p` is nonnegative on `[-β, 1]`. -/
theorem burkholderGap_nonneg {p z : ℝ} (hp : 1 < p) (hz : z ∈ Icc (-burkholderβ p) 1) :
    0 ≤ burkholderGap p (burkholderβ p) z := by
  set β := burkholderβ p with hβdef
  have hp0 : 0 < p := by linarith
  have hβ1 : 1 ≤ β := MathlibExt.Analysis.BeurlingAhlfors.one_le_pstar_sub_one hp
  have hβ0 : 0 ≤ β := by linarith
  set S := burkholderSlope p β
  have hc : Continuous (burkholderGap p β) := continuous_burkholderGap hp0.le β
  -- endpoint values
  have hE1 : 0 ≤ burkholderGap p β 1 := by
    rcases le_or_gt 2 p with h2 | h2
    · rw [hβdef, burkholderβ_of_two_le h2]; exact burkholderGap_one_nonneg_of_two_le h2
    · rw [hβdef, burkholderβ_of_le_two hp h2.le]
      exact burkholderGap_one_nonneg_of_le_two hp h2.le
  have hE2 : 0 ≤ burkholderGap p β (-β) := by
    rcases le_or_gt 2 p with h2 | h2
    · rw [hβdef, burkholderβ_of_two_le h2]; exact burkholderGap_neg_nonneg_of_two_le h2
    · rw [hβdef, burkholderβ_of_le_two hp h2.le]
      exact burkholderGap_neg_nonneg_of_le_two hp h2.le
  have hderiv : ∀ {u v : ℝ}, -β ≤ u → v ≤ 1 → ∀ w ∈ Ioo u v,
      HasDerivAt (burkholderGap p β) (p * (S 0 - S w)) w := fun hu hv w hw =>
    hasDerivAt_burkholderGap ⟨hu.trans_lt hw.1, hw.2.trans_le hv⟩
  have hneg : ∀ {a b : ℝ}, p * (a - b) < 0 → a < b := fun h => by
    by_contra h'; push Not at h'; nlinarith
  have hnonpos : ∀ {a b : ℝ}, a ≤ b → p * (a - b) ≤ 0 := fun h => by nlinarith
  rcases le_total z 0 with hz0 | hz0
  · -- the interval `[-β, 0]`
    refine single_crossing hc.continuousOn (hderiv le_rfl (by norm_num)) ?_ hE2
      (by rw [burkholderGap_zero]) z ⟨hz.1, hz0⟩
    intro y w hy hyw hw hgy
    have hSy := hneg hgy
    apply hnonpos
    rcases le_or_gt 2 p with h2 | h2
    · exact slope_zero_le_of_two_le h2 hβ1 ⟨by linarith, hw.le⟩
    · -- concavity: `w` lies between `y` and `0`
      have hy0 : y < 0 := hyw.trans hw
      set t := w / y with ht
      have ht0 : 0 ≤ t := div_nonneg_of_nonpos hw.le hy0.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one_of_neg hy0]; linarith
      have hwt : (1 - t) * 0 + t * y = w := by
        rw [ht, mul_zero, zero_add, div_mul_cancel₀ _ hy0.ne]
      have := combo_le_slope (β := β) (t := t) (y := 0) (z := y) hp.le h2.le hβ0 ⟨ht0, ht1⟩
        ⟨by linarith, by norm_num⟩ ⟨hy.le, by linarith⟩
      rw [hwt] at this
      nlinarith
  · -- the interval `[0, 1]`
    refine single_crossing hc.continuousOn (hderiv (by linarith) le_rfl) ?_
      (by rw [burkholderGap_zero]) hE1 z ⟨hz0, hz.2⟩
    intro y w hy hyw hw hgy
    have hSy := hneg hgy
    apply hnonpos
    rcases le_or_gt 2 p with h2 | h2
    · -- convexity: `y` lies between `0` and `w`
      have hw0 : 0 < w := hy.trans hyw
      set t := y / w with ht
      have ht0 : 0 ≤ t := div_nonneg hy.le hw0.le
      have ht1 : t ≤ 1 := by rw [ht, div_le_one hw0]; exact hyw.le
      have hyt : (1 - t) * 0 + t * w = y := by
        rw [ht, mul_zero, zero_add, div_mul_cancel₀ _ hw0.ne']
      have := slope_combo_le (β := β) (t := t) (y := 0) (z := w) h2 hβ0 ⟨ht0, ht1⟩
        ⟨by linarith, by norm_num⟩ ⟨by linarith, hw.le⟩
      rw [hyt] at this
      by_contra hcon
      push Not at hcon
      have htpos : 0 < t := div_pos hy hw0
      nlinarith
    · exact absurd hSy (not_lt.mpr
        (slope_le_slope_zero_of_le_two hp.le h2.le hβ1 ⟨hy.le, by linarith⟩))

/-! ## Majorization -/

/-- **Burkholder's majorization** `|y|^p - (p* - 1)^p |x|^p ≤ u_p(x, y)` for every `p > 1`. -/
theorem burkholderMajorizes {p : ℝ} (hp : 1 < p) : BurkholderMajorizes p := by
  intro x y
  set β := burkholderβ p with hβdef
  have hp0 : 0 < p := by linarith
  have hβ1 : 1 ≤ β := MathlibExt.Analysis.BeurlingAhlfors.one_le_pstar_sub_one hp
  have hβ0 : 0 < β := by linarith
  set a := |x| with ha
  set b := |y| with hb
  have ha0 : 0 ≤ a := abs_nonneg x
  have hb0 : 0 ≤ b := abs_nonneg y
  unfold burkholderU
  rw [← ha, ← hb, ← hβdef, burkholderα_eq hp, ← hβdef]
  rcases (add_nonneg ha0 hb0).lt_or_eq with hw | hw
  · set w := a + b with hwdef
    set k := (1 + β) / w with hk
    have hk0 : 0 < k := div_pos (by linarith) hw
    have hkw : k * w = 1 + β := by rw [hk]; field_simp
    have hG := burkholderGap_nonneg (z := k * b - β) hp
      ⟨by nlinarith, by nlinarith [mul_nonneg hk0.le ha0]⟩
    rw [← hβdef] at hG
    unfold burkholderGap at hG
    have hv : 1 - (k * b - β) = k * a := by nlinarith
    rw [hv, show β + (k * b - β) = k * b by ring, Real.mul_rpow hk0.le hb0,
      Real.mul_rpow hk0.le ha0] at hG
    set A := β ^ (p - 1) with hA
    set K := k ^ (p - 1) with hK
    have hA0 : 0 < A := Real.rpow_pos_of_pos hβ0 _
    have hK0 : 0 < K := Real.rpow_pos_of_pos hk0 _
    have hkp : k ^ p = K * k := (rpow_sub_one_mul_self hk0.le hp.le).symm
    have hβp : β ^ p = A * β := (rpow_sub_one_mul_self hβ0.le hp.le).symm
    -- `(β / (1 + β))^{p-1} w^{p-1} = A / K`
    have hfac : (β / (1 + β)) ^ (p - 1) * w ^ (p - 1) = A / K := by
      rw [← Real.mul_rpow (by positivity) hw.le, hA, hK, ← Real.div_rpow hβ0.le hk0.le]
      congr 1
      rw [← hkw]; field_simp
    -- from the gap: `K k (b^p - β^p a^p) ≤ p A k (b - β a)`
    have hmain : K * (b ^ p - β ^ p * a ^ p) ≤ p * A * (b - β * a) := by
      have e : (1 + β) * (k * b - β) = k * (b - β * a) := by
        have : β * (1 + β) = β * (k * w) := by rw [hkw]
        rw [hwdef] at this; nlinarith
      rw [hkp, hβp] at hG
      have e2 : p * (A + A * β) * (k * b - β) = k * (p * A * (b - β * a)) := by
        linear_combination p * A * e
      have e3 : k * (p * A * (b - β * a)) - k * (K * (b ^ p - A * β * a ^ p)) =
          p * (A + A * β) * (k * b - β) - K * k * b ^ p + A * β * (K * k * a ^ p) := by
        rw [e2]; ring
      have : k * (K * (b ^ p - A * β * a ^ p)) ≤ k * (p * A * (b - β * a)) := by
        linarith
      rw [hβp]
      exact le_of_mul_le_mul_left this hk0
    calc b ^ p - β ^ p * a ^ p = (K * (b ^ p - β ^ p * a ^ p)) / K := by field_simp
      _ ≤ (p * A * (b - β * a)) / K := div_le_div_of_nonneg_right hmain hK0.le
      _ = p * (β / (1 + β)) ^ (p - 1) * (b - β * a) * w ^ (p - 1) := by
        rw [show p * (β / (1 + β)) ^ (p - 1) * (b - β * a) * w ^ (p - 1) =
          p * (b - β * a) * ((β / (1 + β)) ^ (p - 1) * w ^ (p - 1)) by ring, hfac]
        ring
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    rw [ha', hb']
    simp [Real.zero_rpow hp0.ne']

/-! ## The sharp inequality from the zigzag property alone -/

/-- **Burkholder's sharp martingale transform inequality** `𝔼|g_N|^p ≤ (p* - 1)^p 𝔼|f_N|^p`,
now resting on the single named property `BurkholderZigzag p`. -/
theorem integral_rpow_le_burkholder_of_zigzag {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℕ m0} [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p)
    (hZ : BurkholderZigzag p) {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε)
    (hf : Martingale f ℱ μ) (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder hp (burkholderMajorizes hp) hZ hT hf hfp N

end MathlibExt.Probability.Martingale.BurkholderMajorization
