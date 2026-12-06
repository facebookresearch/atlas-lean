/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQPotential
public import MathlibExt.GameTheory.MechanismDesign.JQDiminishTop
public import Mathlib.Analysis.Convex.Slope
import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish

/-! # DIMINISH preserves convexity of odds and strict price comparisons

Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing* (arXiv:1811.00763v1),
§5.3, Algorithm 3 (DIMINISH) lowers a buyer's pricing potential
`Ψ(p, F) = log (1 + p (1 - F(p)) / F(p))` (`pricingPotential`) by `∆` at every price
`p ∈ (0, ū]`. At one price the new left CDF value is the closed form
`diminishCDF ∆ p F = p F / (p e^{-∆} + (p - 1) F (1 - e^{-∆}))` from the proof of Lemma 38; its
potential and range are the public `pricingPotential_sub_of_le` and
`mem_Icc_of_le_pricingPotential`.

Write a CDF value `F ∈ (0, 1)` as its odds `Y = F / (1 - F)`, and put `d = e^{-∆}`, `c = 1 - d`.

* `odds_diminishCDF`: DIMINISH acts on odds as `Ȳ = p Y / (d p - c Y)`, the public update
  `JQTopAtom.topOdds c d p Y`, when the denominator is positive;
* `topOdds_den_pos_iff`: for `p > 0` the denominator `d p - c Y` is positive exactly when
  `∆ < Ψ(p, F)`, the range of `∆` on which DIMINISH leaves a value below `1`;
* **Convexity in odds coordinates** (`convexOn_topOdds`): if `Y` is convex on an open set of
positive
  prices where `d p - c Y > 0`, then so is `Ȳ`. For a continuous concave revenue curve with
  nonnegative intercept, its value law has convex odds on its positive domain
(`OddsCurve.odds_convexOn`), and nonnegative,
  nondecreasing convex odds on `(0, ū)` with a finite top `ū` and `Y(0⁺) = 0` come from such a
  curve (`OddsCurve.OddsData`); this is not an equivalence with raw-concavity regularity, which
  uses concavity on the open-closed quantile interval `(0,1]`. The proof replaces the
  tangent comparison in the paper's proof by an explicit identity: the image of an affine `L =
m p + k` lies above its
  tangent at `θ` by `c d k² (p - θ)² / (M(p) M(θ)²)` with `M = d p - c L`;
* **Lemma 16.2, `v̄ = v`** (`diminish_monopoly`): if `Y = p / λ` on `(0, v]` (the normalized affine
  segment), `Y ≥ 0` above `v`, and `v` beats every larger price, then after DIMINISH `Ȳ = p / λ̄`
  on `(0, v]` with `λ̄ = d λ - c` (`topOdds_linear`), and `v` still beats every larger price
  at which the denominator is positive.

A triangular law with scale `r` has odds `p / r` below its top value, so the tests check that
DIMINISH by `∆ < log (1 + r)` maps its CDF values there to those of the scale `d r - c`, and that
`∆ = log (1 + r)` gives the value `1`. They also run the forward route on the curve built from the
convex odds `p²` on `(0, 1)`: the odds of its value law are convex (`OddsCurve.odds_convexOn_Ioo`),
Lemma 18 makes the diminished odds convex, and `OddsCurve.OddsData` turns them into a new
continuous concave curve whose left CDF agrees with the update on `(0,1)`.

The paper states Lemma 18 (§5.4.1; proof in Appendix G.2) as a right supporting-line inequality
for a diminished revenue curve below its monopoly quantile. Here convexity is proved for the odds
map on its positive-denominator domain. The general theorem does not construct an updated law.
-/

@[expose] public section

open Real Set

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant
open JQTopAtom (topOdds)

/-- **DIMINISH at one price.** The scalar expression `p F / (p e^{-∆} + (p - 1) F (1 - e^{-∆}))`.
It is defined for any real inputs, with Lean's real-division convention; this definition alone
does not produce a probability law.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Algorithm 3, and Appendix I,
proof of Lemma 38. For the source's admissible prices this is the diminished left CDF value. -/
noncomputable def diminishCDF (D p F : ℝ) : ℝ :=
  p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))

/-- **DIMINISH on odds.** For `p > 0`, `0 < F < 1` and a positive denominator
`e^{-∆} p - (1 - e^{-∆}) Y` with `Y = F / (1 - F)`, the odds of `diminishCDF ∆ p F` are
`topOdds (1 - e^{-∆}) e^{-∆} p Y`. -/
theorem odds_diminishCDF {D p F : ℝ} (hp : 0 < p) (hF0 : 0 < F) (hF1 : F < 1)
    (hden : 0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * (F / (1 - F))) :
    diminishCDF D p F / (1 - diminishCDF D p F) =
      topOdds (1 - Real.exp (-D)) (Real.exp (-D)) p (F / (1 - F)) := by
  rw [diminishCDF, topOdds]
  generalize Real.exp (-D) = d at *
  have h1F : 0 < 1 - F := by linarith
  have hE : 0 < d * p * (1 - F) - (1 - d) * F := by
    have : d * p * (1 - F) - (1 - d) * F =
        (d * p - (1 - d) * (F / (1 - F))) * (1 - F) := by field_simp
    rw [this]; positivity
  have hN : p * d + (p - 1) * F * (1 - d) - p * F = d * p * (1 - F) - (1 - d) * F := by ring
  have hNpos : 0 < p * d + (p - 1) * F * (1 - d) := by nlinarith [mul_pos hp hF0]
  have hDen : d * p - (1 - d) * (F / (1 - F)) = (d * p * (1 - F) - (1 - d) * F) / (1 - F) := by
    field_simp
  have hone : 1 - p * F / (p * d + (p - 1) * F * (1 - d)) =
      (d * p * (1 - F) - (1 - d) * F) / (p * d + (p - 1) * F * (1 - d)) := by
    rw [eq_div_iff hNpos.ne', sub_mul, div_mul_cancel₀ _ hNpos.ne']
    linarith [hN]
  rw [hone, hDen]
  rw [div_div_div_cancel_right₀ hNpos.ne', ← mul_div_assoc, div_div_div_cancel_right₀ h1F.ne']

/-- **Positive denominator exactly below the potential.** For `p > 0` and `0 < F < 1` with odds
`Y = F / (1 - F)`, the denominator `e^{-∆} p - (1 - e^{-∆}) Y` of `odds_diminishCDF` is positive
exactly when `∆ < Ψ(p, F)`. This equivalence is for a single price and a strictly interior CDF
value; it does not assert that an entire function is a CDF. -/
theorem topOdds_den_pos_iff {D p F : ℝ} (hp : 0 < p) (hF0 : 0 < F) (hF1 : F < 1) :
    0 < Real.exp (-D) * p - (1 - Real.exp (-D)) * (F / (1 - F)) ↔
      D < pricingPotential (fun _ => F) p := by
  have h1F : 0 < 1 - F := by linarith
  have hY : 0 < F / (1 - F) := div_pos hF0 h1F
  have hX : 0 < 1 + p * ((1 - F) / F) := by
    have : 0 < p * ((1 - F) / F) := mul_pos hp (div_pos h1F hF0)
    linarith
  have hiff : D < pricingPotential (fun _ => F) p ↔ Real.exp D < 1 + p * ((1 - F) / F) := by
    simp only [pricingPotential]
    rw [Real.lt_log_iff_exp_lt hX]
  rw [hiff, Real.exp_neg]
  have he := Real.exp_pos D
  have key : (Real.exp D)⁻¹ * p - (1 - (Real.exp D)⁻¹) * (F / (1 - F)) =
      (F / (1 - F)) / Real.exp D * (1 + p * ((1 - F) / F) - Real.exp D) := by
    field_simp
    ring
  rw [key]
  constructor
  · intro h
    have := (mul_pos_iff_of_pos_left (div_pos hY he)).1 h
    linarith
  · intro h
    exact mul_pos (div_pos hY he) (by linarith)

/-- DIMINISH is monotone in the odds. -/
private theorem topOdds_mono {c d p y y' : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hyy : y ≤ y') (hM : 0 < d * p - c * y') :
    topOdds c d p y ≤ topOdds c d p y' := by
  have hM' : 0 < d * p - c * y := by nlinarith
  unfold topOdds
  rw [div_le_div_iff₀ hM' hM]
  nlinarith [mul_nonneg (mul_nonneg hp hd) (mul_nonneg hp (sub_nonneg.2 hyy))]

/-- **The image of an affine function lies above its tangent.** -/
private theorem topOdds_affine_ge {c d m k p θ : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hMp : 0 < d * p - c * (m * p + k)) (hMθ : 0 < d * θ - c * (m * θ + k)) :
    topOdds c d θ (m * θ + k) +
        ((2 * m * θ + k) * (d * θ - c * (m * θ + k)) - θ * (m * θ + k) * (d - c * m)) /
          (d * θ - c * (m * θ + k)) ^ 2 * (p - θ) ≤
      topOdds c d p (m * p + k) := by
  have hp' := hMp.ne'
  have hθ' := hMθ.ne'
  have key : topOdds c d p (m * p + k) - (topOdds c d θ (m * θ + k) +
      ((2 * m * θ + k) * (d * θ - c * (m * θ + k)) - θ * (m * θ + k) * (d - c * m)) /
        (d * θ - c * (m * θ + k)) ^ 2 * (p - θ)) =
      c * d * k ^ 2 * (p - θ) ^ 2 /
        ((d * p - c * (m * p + k)) * (d * θ - c * (m * θ + k)) ^ 2) := by
    unfold topOdds
    generalize hA : d * p - c * (m * p + k) = A at *
    generalize hB : d * θ - c * (m * θ + k) = B at *
    field_simp
    rw [← hA, ← hB]
    ring
  have : 0 ≤ c * d * k ^ 2 * (p - θ) ^ 2 /
      ((d * p - c * (m * p + k)) * (d * θ - c * (m * θ + k)) ^ 2) := by positivity
  linarith

/-- A function with a supporting affine function at every point of a convex set is convex. -/
private theorem convexOn_of_supporting {D : Set ℝ} {f : ℝ → ℝ} (hD : Convex ℝ D)
    (h : ∀ θ ∈ D, ∃ s, ∀ p ∈ D, f θ + s * (p - θ) ≤ f p) : ConvexOn ℝ D f := by
  refine ⟨hD, fun x hx y hy a b ha hb hab => ?_⟩
  obtain ⟨s, hs⟩ := h _ (hD hx hy ha hb hab)
  have h1 := hs x hx
  have h2 := hs y hy
  simp only [smul_eq_mul] at h1 h2 ⊢
  have e : a * (f (a * x + b * y) + s * (x - (a * x + b * y))) +
      b * (f (a * x + b * y) + s * (y - (a * x + b * y))) = f (a * x + b * y) := by
    have : b = 1 - a := by linarith
    subst this; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- A convex function on an open set of reals has a supporting line at each point. -/
private theorem exists_supporting_of_convexOn {D : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ D f)
    (hDo : IsOpen D) {θ : ℝ} (hθ : θ ∈ D) : ∃ s, ∀ p ∈ D, f θ + s * (p - θ) ≤ f p := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo θ hθ
  have hr : θ + ε / 2 ∈ D := hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_pos] <;>
    linarith)
  have hl : θ - ε / 2 ∈ D := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show θ - ε / 2 - θ = -(ε / 2) by ring, abs_neg,
      abs_of_pos] <;> linarith)
  set T := (fun t => (f t - f θ) / (t - θ)) '' {t ∈ D | θ < t}
  have hTne : T.Nonempty := ⟨_, ⟨θ + ε / 2, ⟨hr, by linarith⟩, rfl⟩⟩
  have hleft : ∀ p ∈ D, p < θ → ∀ y ∈ T, (f θ - f p) / (θ - p) ≤ y := by
    rintro p hp hpθ _ ⟨t, ⟨ht, hθt⟩, rfl⟩
    exact hf.slope_mono_adjacent hp ht hpθ hθt
  have hbdd : BddBelow T := ⟨_, hleft _ hl (by linarith)⟩
  refine ⟨sInf T, fun p hp => ?_⟩
  rcases lt_trichotomy p θ with h | rfl | h
  · have := le_csInf hTne (hleft p hp h)
    rw [div_le_iff₀ (by linarith)] at this
    nlinarith
  · simp
  · have := csInf_le hbdd ⟨p, ⟨hp, h⟩, rfl⟩
    rw [le_div_iff₀ (by linarith)] at this
    nlinarith

/-- **Convexity after the odds update.** Let `c, d ≥ 0` and let `Y` be convex on an open set
`D` of positive
prices with `d p - c Y(p) > 0` on `D`. Then `p ↦ topOdds c d p (Y p)` is convex on `D`. With
`d = e^{-∆}`, `c = 1 - d` and `Y` the odds of a CDF `F` taking values in `(0,1)` on `D`,
the positivity condition says
`∆ < Ψ(p, F)` on `D` by `topOdds_den_pos_iff`.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.4.1, Lemma 18 and Appendix G.2.
The paper states a supporting-line inequality in quantile space for its diminished buyer. The
claim here is convexity in price-space odds, with the open domain and denominator given. -/
theorem convexOn_topOdds {D : Set ℝ} {Y : ℝ → ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hDo : IsOpen D) (hDpos : D ⊆ Ioi 0) (hY : ConvexOn ℝ D Y)
    (hM : ∀ p ∈ D, 0 < d * p - c * Y p) :
    ConvexOn ℝ D (fun p => topOdds c d p (Y p)) := by
  refine convexOn_of_supporting hY.1 fun θ hθ => ?_
  obtain ⟨s₀, hs₀⟩ := exists_supporting_of_convexOn hY hDo hθ
  set k := Y θ - s₀ * θ
  have hL : ∀ p, s₀ * p + k = Y θ + s₀ * (p - θ) := fun p => by ring
  have hLθ : s₀ * θ + k = Y θ := by rw [hL]; ring
  refine ⟨((2 * s₀ * θ + k) * (d * θ - c * (s₀ * θ + k)) - θ * (s₀ * θ + k) * (d - c * s₀)) /
    (d * θ - c * (s₀ * θ + k)) ^ 2, fun p hp => ?_⟩
  have hLp : s₀ * p + k ≤ Y p := by rw [hL]; exact hs₀ p hp
  have hMp : 0 < d * p - c * (s₀ * p + k) := by nlinarith [hM p hp]
  have hMθ : 0 < d * θ - c * (s₀ * θ + k) := by rw [hLθ]; exact hM θ hθ
  have h1 := topOdds_affine_ge hc hd hMp hMθ
  have h2 := topOdds_mono hc hd (le_of_lt (hDpos hp)) hLp (hM p hp)
  have e : topOdds c d θ (s₀ * θ + k) = topOdds c d θ (Y θ) := by rw [hLθ]
  linarith

/-! ### `v̄ = v` -/

/-- **Affine segment.** For `p, λ > 0` and `d λ - c > 0`, DIMINISH maps the linear odds `p / λ` to
`p / (d λ - c)`. -/
theorem topOdds_linear {c d lam p : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hl : 0 < d * lam - c) : topOdds c d p (p / lam) = p / (d * lam - c) := by
  unfold topOdds
  have : d * p - c * (p / lam) = p * (d * lam - c) / lam := by field_simp
  rw [this]
  field_simp

/-- Revenue comparison against the monopoly price, in odds: for `v, λ > 0` and `y > -1`, the
revenue `p / (1 + y)` of the price `p` is below the revenue `v / (1 + v / λ)` of `v` exactly when
`p / λ + (p - v) / v < y`. -/
theorem rev_lt_iff {p v lam y : ℝ} (hv : 0 < v) (hlam : 0 < lam) (hy : -1 < y) :
    p / (1 + y) < v / (1 + v / lam) ↔ p / lam + (p - v) / v < y := by
  have h1 : 0 < 1 + y := by linarith
  have h2 : 0 < 1 + v / lam := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  constructor
  · intro h
    have : p / lam + (p - v) / v = (p * (1 + v / lam) - v) / v := by field_simp; ring
    rw [this, div_lt_iff₀ hv]
    linarith
  · intro h
    have : p / lam + (p - v) / v = (p * (1 + v / lam) - v) / v := by field_simp; ring
    rw [this, div_lt_iff₀ hv] at h
    linarith

/-- **Strict revenue comparisons after DIMINISH.** Let `c + d = 1`, `c ≥ 0`, `λ > 0` with `λ̄
= d λ - c > 0`, `v > 0`,
odds `Y = p / λ` on `(0, v]` and `Y ≥ 0` above `v`. Then after DIMINISH the odds are `p / λ̄` on
`(0, v]`, and every price `p > v` with `d p - c Y(p) > 0` whose revenue `p / (1 + Y(p))` is below
the revenue `v / (1 + v / λ)` of `v` still has revenue below that of `v` after DIMINISH,
`v / (1 + v / λ̄)`. For actual odds `Y = F / (1 - F)` with `0 < F(v) < 1` and `d = e^{-∆}`,
`c = 1 - d`, the
condition `λ̄ > 0` is equivalent to `∆ < Ψ(v, F)` at `v`. The conclusion compares the stated
prices; it does not construct a transformed law or an unrestricted maximizing price.

Source: Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, §5.3, Lemma 16.2 (proof in Appendix F).
For the subroutine's buyers the paper compares the monopoly quantiles and preserves the monopoly
price. This statement gives the linear segment and the displayed conditional price comparison. -/
theorem diminish_monopoly {c d lam v : ℝ} {Y : ℝ → ℝ} (hc : 0 ≤ c) (hcd : c + d = 1)
    (hlam : 0 < lam) (hl : 0 < d * lam - c) (hv : 0 < v)
    (hlin : ∀ p ∈ Ioc 0 v, Y p = p / lam) (hYnn : ∀ p, v < p → 0 ≤ Y p) :
    (∀ p ∈ Ioc 0 v, topOdds c d p (Y p) = p / (d * lam - c)) ∧
      ∀ p, v < p → 0 < d * p - c * Y p → p / (1 + Y p) < v / (1 + v / lam) →
        p / (1 + topOdds c d p (Y p)) < v / (1 + v / (d * lam - c)) := by
  refine ⟨fun p hp => by rw [hlin p hp]; exact topOdds_linear hp.1 hlam hl,
    fun p hpv hM hrev => ?_⟩
  have hp : 0 < p := hv.trans hpv
  have hd : 0 < d := by nlinarith
  have hpv' : 0 < (p - v) / v := div_pos (by linarith) hv
  have hpl : 0 < p / lam := div_pos hp hlam
  -- the hypothesis in odds form
  have hY : p / lam + (p - v) / v < Y p :=
    (rev_lt_iff hv hlam (by linarith [hYnn p hpv])).1 hrev
  set Z := Y p - p / lam
  have hZ : (p - v) / v < Z := by simp only [Z]; linarith
  have hYp : 0 < Y p := by linarith
  have key : topOdds c d p (Y p) - p / (d * lam - c) =
      p * d * lam / ((d * p - c * Y p) * (d * lam - c)) * Z := by
    unfold topOdds
    simp only [Z]
    generalize hA : d * p - c * Y p = A at *
    field_simp
    rw [← hA]
    ring
  have hfac : 1 ≤ p * d * lam / ((d * p - c * Y p) * (d * lam - c)) := by
    rw [one_le_div (by positivity)]
    have hc' : c = 1 - d := by linarith
    subst hc'
    nlinarith [mul_nonneg hc (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hd.le hlam.le) hp.le)
      (mul_nonneg hd.le hp.le)) (mul_nonneg hYp.le hl.le))]
  have hZ0 : 0 < Z := lt_trans hpv' hZ
  have hbar : p / (d * lam - c) + (p - v) / v < topOdds c d p (Y p) := by
    have : Z ≤ p * d * lam / ((d * p - c * Y p) * (d * lam - c)) * Z :=
      le_mul_of_one_le_left hZ0.le hfac
    linarith
  have hy : -1 < topOdds c d p (Y p) := by
    have : 0 < p / (d * lam - c) := div_pos hp hl
    linarith
  exact (rev_lt_iff hv hl hy).2 hbar

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
