/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PotentialLaw

/-! # Constraint (C1) in quantile form, and its preservation by DIMINISH (JQ Lemma 19)

Constraint (C1) of Program (P1) in Jin, Lu, Qi, Tang and Xiao (arXiv:1811.00763) asks that the
virtual value `Φ` be at least `1` above the monopoly price. For a revenue curve `r` with monopoly
quantile `q̄` it is the quantile-form premise of Lemma 20: `1 ≤ ∂₊r(u)` for `u ∈ (0, q̄)`.

This file works with the derivative-free quantity `g(p) = (p - 1) s(p)`, where
`s(p) = sellQuantile r p` is the probability of a sale at price `p` (for a density, `g' ≤ 0` is
`Φ ≥ 1`).

* `one_le_rightSlope_of_antitoneOn`: if `g` is antitone on `[v, ∞)`, `v ≥ 1`, `s(v) = q̄` and
  `r(q̄) = v q̄`, then `1 ≤ ∂₊r(u)` for `u ∈ (0, q̄)`: the premise `hC1` of Lemma 20.
* `antitoneOn_diminishSale`: **Lemma 19, derivative-free.** DIMINISH maps the sale probability
  `s` to `s̄ = 1 - diminishCDF ∆ p (1 - s)`. For `∆ ≥ 0`, if `p ↦ (p - 1) s(p)` is antitone on a
  set of prices `p > 1` where `0 < s < 1`, so is `p ↦ (p - 1) s̄(p)`. The proof is
  the closed form `ḡ = (g (p d + c) - c (p - 1)) / (p - c - c g)`, increasing in `g` and with
  `∂ḡ/∂p = -c d (1 + g)² / (p - c - c g)² ≤ 0` (here as an exact cross-multiplied identity).
-/

@[expose] public section

open Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw

variable {r : ℝ → ℝ}

/-- `r(u)/u` is at least `r(q)/q` for `0 < u ≤ q` (prices decrease with quantile). -/
private theorem price_mono (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0) {u q : ℝ}
    (hu : 0 < u) (huq : u ≤ q) (hq1 : q ≤ 1) : r q / q * u ≤ r u := by
  have hq : 0 < q := hu.trans_le huq
  have hmem : q ∈ sellSet r (r q / q) := ⟨⟨hq.le, hq1⟩, by rw [div_mul_cancel₀ _ hq.ne']⟩
  exact (mem_sellSet_of_le hr hr0 hmem hu huq).2

/-- **(C1) in quantile form from antitone `(p - 1) * sellQuantile r p`.** Let `r` be concave on
`[0, 1]` with `r(0) ≥ 0`, `v ≥ 1`, `0 < q ≤ 1`, `r(q) = v * q`, and `sellQuantile r v = q`. If
`p ↦ (p - 1) * sellQuantile r p` is antitone on `[v, ∞)`, then `1 ≤ rightSlope r u` for every `u
∈ (0, q)`. -/
theorem one_le_rightSlope_of_antitoneOn (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0)
    {v q : ℝ} (hv : 1 ≤ v) (hq : q ∈ Ioc (0 : ℝ) 1) (hrq : r q = v * q)
    (hsv : sellQuantile r v = q)
    (hg : AntitoneOn (fun p => (p - 1) * sellQuantile r p) (Ici v)) {u : ℝ}
    (hu : u ∈ Ioo 0 q) : 1 ≤ rightSlope r u := by
  have hu1 : u < 1 := hu.2.trans_le hq.2
  -- the price at `u` is at least `v`
  set pu := r u / u with hpu
  have hpv : v ≤ pu := by
    have := price_mono hr hr0 hu.1 hu.2.le hq.2
    rw [hrq, mul_div_assoc, div_self hq.1.ne', mul_one] at this
    rw [hpu, le_div_iff₀ hu.1]; linarith
  -- `u` sells at its own price
  have hsu : u ≤ sellQuantile r pu :=
    le_csSup (bddAbove_sellSet pu) ⟨⟨hu.1.le, hu1.le⟩, by rw [hpu, div_mul_cancel₀ _ hu.1.ne']⟩
  -- `r(u) - u ≤ g(pu) ≤ g(v) = r(q) - q`
  have h1 : r u - u ≤ (pu - 1) * sellQuantile r pu := by
    have : r u - u = (pu - 1) * u := by rw [hpu, sub_mul, div_mul_cancel₀ _ hu.1.ne', one_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_left hsu (by linarith)
  have h2 := hg (show v ∈ Ici v from le_rfl) (show pu ∈ Ici v from hpv) hpv
  simp only [hsv] at h2
  have hslope : 1 ≤ slope r u q := by
    rw [slope_def_field, le_div_iff₀ (by linarith [hu.2])]
    nlinarith
  have hd := SingleItemPricing.hasDerivWithinAt_rightSlope
    (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) ⟨hu.1, hu1⟩
  exact hslope.trans (hr.slope_le_of_hasDerivWithinAt_Ioi ⟨hu.1.le, hu1.le⟩ ⟨hq.1.le, hq.2⟩ hu.2 hd)

/-! ### Lemma 19, derivative-free -/

/-- The scalar update `1 - diminishCDF D p (1 - s)`, defined for all real inputs. This
definition alone gives no probability-range guarantee. -/
noncomputable def diminishSale (D p s : ℝ) : ℝ := 1 - diminishCDF D p (1 - s)

/-- The rational quotient `(g * (p * d + c) - c * (p - 1)) / (p - c - c * g)`, defined for all
real inputs `c, d, p, g`. -/
noncomputable def gBar (c d p g : ℝ) : ℝ := (g * (p * d + c) - c * (p - 1)) / (p - c - c * g)

/-- `(p - 1) s̄ = gBar c d p ((p - 1) s)` for `p > 1`, `0 < s < 1`, with `c = 1 - e^{-∆}` and
`d = e^{-∆}`. -/
theorem mul_diminishSale_eq {D p s : ℝ} (hp : 1 < p) (hs0 : 0 < s) (hs1 : s < 1) :
    (p - 1) * diminishSale D p s =
      gBar (1 - Real.exp (-D)) (Real.exp (-D)) p ((p - 1) * s) := by
  unfold diminishSale gBar
  rw [diminishCDF]
  have hd := Real.exp_pos (-D)
  generalize Real.exp (-D) = d at *
  have hM : p * d + (p - 1) * (1 - s) * (1 - d) = p - (1 - d) - (1 - d) * ((p - 1) * s) := by ring
  have hpos : 0 < p - (1 - d) - (1 - d) * ((p - 1) * s) := by
    have : p - (1 - d) - (1 - d) * ((p - 1) * s) = d * (1 + (p - 1) * s) + (p - 1) * (1 - s) := by
      ring
    rw [this]
    have : 0 < (p - 1) * (1 - s) := mul_pos (by linarith) (by linarith)
    positivity
  rw [hM, one_sub_div hpos.ne', ← mul_div_assoc]
  congr 1
  ring

/-- For `0 ≤ c`, `0 ≤ d`, `c + d = 1`, `g ≤ g'`, and `0 < p - c - c * g'`, `gBar c d p g ≤ gBar
c d p g'`. -/
theorem gBar_mono_g {c d p g g' : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (hgg : g ≤ g')
    (hD : 0 < p - c - c * g') :
    gBar c d p g ≤ gBar c d p g' := by
  have hD' : 0 < p - c - c * g := by nlinarith
  unfold gBar
  rw [div_le_div_iff₀ hD' hD]
  have key : (g' * (p * d + c) - c * (p - 1)) * (p - c - c * g) -
      (g * (p * d + c) - c * (p - 1)) * (p - c - c * g') = (g' - g) * p ^ 2 * d := by
    have : c = 1 - d := by linarith
    subst this; ring
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hgg) (sq_nonneg p)) hd]

/-- For `0 ≤ c`, `0 ≤ d`, `c + d = 1`, `p ≤ p'`, and `0 < p - c - c * g`, `gBar c d p' g ≤ gBar
c d p g`. -/
theorem gBar_anti_p {c d p p' g : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : c + d = 1) (hpp : p ≤ p')
    (hD : 0 < p - c - c * g) :
    gBar c d p' g ≤ gBar c d p g := by
  have hD' : 0 < p' - c - c * g := by linarith
  unfold gBar
  rw [div_le_div_iff₀ hD' hD]
  have key : (g * (p * d + c) - c * (p - 1)) * (p' - c - c * g) -
      (g * (p' * d + c) - c * (p' - 1)) * (p - c - c * g) =
      c * d * (1 + g) ^ 2 * (p' - p) := by
    have : c = 1 - d := by linarith
    subst this; ring
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hc hd) (sq_nonneg (1 + g))) (sub_nonneg.2 hpp)]

/-- **Lemma 19, derivative-free.** Let `s` be a sale probability with `0 < s < 1` on a set `S` of
prices `p > 1` with `p ↦ (p - 1) s(p)` antitone on `S`, and `∆ ≥ 0`. Then `p ↦ (p - 1) s̄(p)` is
antitone on `S`. (That `s̄` is a probability needs `∆` at most the potential; the monotonicity
does not.) -/
theorem antitoneOn_diminishSale {S : Set ℝ} {s : ℝ → ℝ} {D : ℝ} (hD0 : 0 ≤ D)
    (hS : S ⊆ Ioi 1) (hs0 : ∀ p ∈ S, 0 < s p) (hs1 : ∀ p ∈ S, s p < 1)
    (hg : AntitoneOn (fun p => (p - 1) * s p) S) :
    AntitoneOn (fun p => (p - 1) * diminishSale D p (s p)) S := by
  set d := Real.exp (-D) with hdd
  set c := 1 - d with hcc
  have hd0 : 0 < d := Real.exp_pos _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcd : c + d = 1 := by ring
  -- positivity of the denominator: `p - c - c g = d (1 + g) + (p - 1)(1 - s)`
  have hpos : ∀ p ∈ S, 0 < p - c - c * ((p - 1) * s p) := by
    intro p hp
    have hp1 : 1 < p := hS hp
    have : p - c - c * ((p - 1) * s p) = d * (1 + (p - 1) * s p) + (p - 1) * (1 - s p) := by
      rw [hcc]; ring
    rw [this]
    have h1 : 0 < (p - 1) * (1 - s p) := mul_pos (by linarith) (by linarith [hs1 p hp])
    have h2 : 0 ≤ (p - 1) * s p := mul_nonneg (by linarith) (hs0 p hp).le
    positivity
  intro x hx y hy hxy
  simp only
  rw [mul_diminishSale_eq (hS hx) (hs0 x hx) (hs1 x hx),
    mul_diminishSale_eq (hS hy) (hs0 y hy) (hs1 y hy)]
  calc gBar c d y ((y - 1) * s y) ≤ gBar c d y ((x - 1) * s x) :=
        gBar_mono_g hc0 hd0.le hcd (hg hx hy hxy) (by
          have h1 := hpos x hx
          have : 0 ≤ (y - x) := by linarith
          nlinarith [hc0])
    _ ≤ gBar c d x ((x - 1) * s x) := gBar_anti_p hc0 hd0.le hcd hxy (hpos x hx)

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
