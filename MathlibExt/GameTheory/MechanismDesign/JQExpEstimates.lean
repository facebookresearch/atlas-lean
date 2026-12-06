/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQContinuumEstimates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential comparisons of the potential budget `R` and of `Q`

Lemma 28 of Jin, Lu, Qi, Tang and Xiao, *Tight approximation ratio of anonymous pricing*
(arXiv:1811.00763, Appendix B.3, "Useful inequalities for Lemma 22 and Lemma 21"), items 2, 3
and 4, for `1 < x ≤ y`, with `R` and `Q` the functions of `AnonymousPricingConstant`:

* `one_sub_exp_neg_Q_sub_ge` and `one_sub_exp_neg_Q_sub_le` (item 2):
  `(1 / y) (1 - exp(-(R x - R y))) ≤ 1 - exp(-(Q x - Q y)) ≤ (1 / x) (1 - exp(-(R x - R y)))`;
* `inv_le_exp_R_sub_div` (item 3): `1 / y ≤ exp (R x - R y) / (x + exp (R x - R y) - 1)`;
* `sub_one_mul_exp_R_sub_div_le` (item 4):
  `(x - 1) exp (R x - R y) / (x + exp (R x - R y) - 1) ≤ 1 - 1 / y`.

The lower bound of item 2 follows from the landed comparison `R x - R y ≤ y (Q x - Q y)`
(`Q_sub_le_R_sub_le`) and the concavity of `t ↦ 1 - exp (-t)`. Item 1, used for Lemma 22, is not
proved here. At `x = y` every inequality is an equality.
-/

@[expose] public section

open Real Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

private theorem log_sq_div_sq_sub_one_ge {t : ℝ} (ht : 1 < t) :
    1 / t ^ 2 ≤ Real.log (t ^ 2 / (t ^ 2 - 1)) := by
  have ht21 : 0 < t ^ 2 - 1 := by nlinarith
  have ht2 : 0 < t ^ 2 := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos ht2 ht21)
  have heq : 1 - (t ^ 2 / (t ^ 2 - 1))⁻¹ = 1 / t ^ 2 := by
    field_simp
    ring
  linarith

private theorem monotoneOn_log_add_R_sub_Q :
    MonotoneOn (fun t => Real.log t + R t - Q t) (Ioi 1) := by
  have hderiv : ∀ t ∈ Ioi (1 : ℝ),
      HasDerivAt (fun s => Real.log s + R s - Q s) (t⁻¹ + (1 - t⁻¹) * RDeriv t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [mem_Ioi.1 ht]
    have h := ((Real.hasDerivAt_log ht0).add (hasDerivAt_R' ht)).sub (hasDerivAt_Q ht)
    refine h.congr_deriv ?_
    rw [QDeriv_eq_RDeriv_div ht]
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 1)
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  rw [(hderiv t ht).deriv]
  have ht0 : 0 < t := by linarith [mem_Ioi.1 ht]
  have ht21 : 0 < t ^ 2 - 1 := by nlinarith [mem_Ioi.1 ht]
  have hlog : 0 < Real.log (t ^ 2 / (t ^ 2 - 1)) :=
    Real.log_pos (by rw [one_lt_div ht21]; nlinarith [mem_Ioi.1 ht])
  have hRd : -(2 / (t ^ 2 - 1)) < RDeriv t := by
    unfold RDeriv
    linarith
  have h1t : 0 < 1 - t⁻¹ := by
    rw [sub_pos, inv_lt_one_iff₀]
    exact Or.inr ht
  have hstep : t⁻¹ + (1 - t⁻¹) * (-(2 / (t ^ 2 - 1))) = (t - 1) / (t * (t + 1)) := by
    have ht1 : t + 1 ≠ 0 := by linarith [mem_Ioi.1 ht]
    have htsq : t ^ 2 - 1 ≠ 0 := ht21.ne'
    field_simp
    ring
  have hpos : 0 < (t - 1) / (t * (t + 1)) := by
    have : 0 < t - 1 := by linarith [mem_Ioi.1 ht]
    have : 0 < t + 1 := by linarith [mem_Ioi.1 ht]
    positivity
  nlinarith


/-- For `t ≥ 0` and `y ≥ 1`, `(1 / y) (1 - exp (-t)) ≤ 1 - exp (-(t / y))`: the concave function
`s ↦ 1 - exp (-s)`, which vanishes at `0`, lies above its chord. -/
private theorem one_div_mul_one_sub_exp_le {t y : ℝ} (hy : 1 ≤ y) :
    1 / y * (1 - Real.exp (-t)) ≤ 1 - Real.exp (-(t / y)) := by
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hs : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  rcases convexOn_exp with ⟨_, hconv⟩
  have h := hconv (x := -t) (y := 0) (Set.mem_univ _) (Set.mem_univ (0 : ℝ))
    (a := y⁻¹) (b := 1 - y⁻¹) (inv_nonneg.mpr hy0.le) (sub_nonneg.mpr hs) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have he : y⁻¹ * -t = -(t / y) := by rw [div_eq_mul_inv]; ring
  rw [he] at h
  rw [one_div]
  linarith

/-- **Lower bound on the exponential drop of `Q`.** For `1 < x ≤ y`,
`(1 / y) (1 - exp (-(R x - R y))) ≤ 1 - exp (-(Q x - Q y))` (Lemma 28.2 of Jin, Lu, Qi, Tang and
Xiao, arXiv:1811.00763, first inequality). -/
theorem one_sub_exp_neg_Q_sub_ge {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / y * (1 - Real.exp (-(R x - R y))) ≤ 1 - Real.exp (-(Q x - Q y)) := by
  have hy : 1 ≤ y := (hx.trans_le hxy).le
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hRQ := (Q_sub_le_R_sub_le hx hxy).2
  refine (one_div_mul_one_sub_exp_le hy).trans ?_
  have : (R x - R y) / y ≤ Q x - Q y := by
    rw [div_le_iff₀ hy0]; linarith
  linarith [Real.exp_le_exp.mpr (neg_le_neg this)]

/-- **Upper bound on the exponential drop of `Q`.** For `1 < x ≤ y`,
`1 - exp (-(Q x - Q y)) ≤ (1 / x) (1 - exp (-(R x - R y)))` (Lemma 28.2 of Jin, Lu, Qi, Tang and
Xiao, arXiv:1811.00763, second inequality). -/
theorem one_sub_exp_neg_Q_sub_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 - Real.exp (-(Q x - Q y)) ≤ 1 / x * (1 - Real.exp (-(R x - R y))) := by
  set G : ℝ → ℝ := fun t =>
    1 / x * (1 - Real.exp (-(R x - R t))) - (1 - Real.exp (-(Q x - Q t))) with hG
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt G
        ((1 / x) * (-QDeriv t) * Real.exp (-R x + Q t) *
          (t * Real.exp (R t - Q t) - x * Real.exp (R x - Q x))) t := by
    intro t ht
    have ht1 : 1 < t := hx.trans_le ht
    have hx0 : x ≠ 0 := by linarith
    have hR := (((((hasDerivAt_R ht1).const_sub (R x)).neg).exp).const_sub 1).const_mul (1 / x)
    have hQ := ((((hasDerivAt_Q ht1).const_sub (Q x)).neg).exp).const_sub 1
    refine (hR.sub hQ).congr_deriv ?_
    have he1 : Real.exp (-R x + Q t) * Real.exp (R t - Q t) = Real.exp (-(R x - R t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-R x + Q t) * Real.exp (R x - Q x) = Real.exp (-(Q x - Q t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg1 : (-fun s => R x - R s) t = -(R x - R t) := rfl
    have hneg2 : (-fun s => Q x - Q s) t = -(Q x - Q t) := rfl
    rw [hneg1, hneg2]
    calc 1 / x * -(Real.exp (-(R x - R t)) * - -(t * QDeriv t)) -
            -(Real.exp (-(Q x - Q t)) * - -QDeriv t)
        = (1 / x) * (-QDeriv t) *
            (t * Real.exp (-(R x - R t)) - x * Real.exp (-(Q x - Q t))) := by
            field_simp; ring
      _ = (1 / x) * (-QDeriv t) *
            (t * (Real.exp (-R x + Q t) * Real.exp (R t - Q t)) -
              x * (Real.exp (-R x + Q t) * Real.exp (R x - Q x))) := by
            rw [he1, he2]
      _ = (1 / x) * (-QDeriv t) * Real.exp (-R x + Q t) *
            (t * Real.exp (R t - Q t) - x * Real.exp (R x - Q x)) := by ring
  have hmono : MonotoneOn G (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 < t := hx.trans ht
    have hx0 : 0 < x := by linarith
    have ht0 : 0 < t := by linarith
    rw [(hderiv t ht.le).deriv]
    have hQ := QDeriv_neg ht1
    have hg : Real.log x + R x - Q x ≤ Real.log t + R t - Q t :=
      monotoneOn_log_add_R_sub_Q hx ht1 ht.le
    have hexp : x * Real.exp (R x - Q x) ≤ t * Real.exp (R t - Q t) := by
      have he : ∀ u : ℝ, 0 < u → u * Real.exp (R u - Q u) = Real.exp (Real.log u + R u - Q u) := by
        intro u hu
        rw [add_sub_assoc, Real.exp_add, Real.exp_log hu]
      rw [he x hx0, he t ht0]
      exact Real.exp_le_exp.mpr hg
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le)
      (by linarith)
  have hge : G x ≤ G y := hmono (mem_Ici.mpr le_rfl) hxy hxy
  have hGx : G x = 0 := by simp [hG]
  rw [hGx] at hge
  linarith

/-- **Lower bound on the ratio of the exponential drop of `R`.** For `1 < x ≤ y`,
`1 / y ≤ exp (R x - R y) / (x + exp (R x - R y) - 1)` (Lemma 28.3 of Jin, Lu, Qi, Tang and Xiao,
arXiv:1811.00763). -/
theorem inv_le_exp_R_sub_div {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    1 / y ≤ Real.exp (R x - R y) / (x + Real.exp (R x - R y) - 1) := by
  -- Only `R y ≤ R x` is used.
  have hy : 1 < y := hx.trans_le hxy
  have hR : R y ≤ R x := strictAntiOn_R.antitoneOn hx hy hxy
  have hE : 1 ≤ Real.exp (R x - R y) := Real.one_le_exp (by linarith)
  have hden : 0 < x + Real.exp (R x - R y) - 1 := by linarith
  rw [div_le_div_iff₀ (by linarith) hden]
  nlinarith

/-- **Upper bound on the ratio of the exponential drop of `R`.** For `1 < x ≤ y`,
`(x - 1) exp (R x - R y) / (x + exp (R x - R y) - 1) ≤ 1 - 1 / y` (Lemma 28.4 of Jin, Lu, Qi,
Tang and Xiao, arXiv:1811.00763). -/
theorem sub_one_mul_exp_R_sub_div_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (x - 1) * (Real.exp (R x - R y) / (x + Real.exp (R x - R y) - 1)) ≤ 1 - 1 / y := by
  have hy : 1 < y := hx.trans_le hxy
  -- First prove `G₄ y := (1 / (x - 1) - 1 / (y - 1)) - (1 - exp (-(R x - R y))) ≥ 0`.
  set G : ℝ → ℝ := fun t =>
    (1 / (x - 1) - 1 / (t - 1)) - (1 - Real.exp (-(R x - R t))) with hG
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt G (1 / (t - 1) ^ 2 + Real.exp (-(R x - R t)) * RDeriv t) t := by
    intro t ht
    have ht1 : 1 < t := hx.trans_le ht
    have htne : t - 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 / (x - 1) - 1 / (s - 1)) (1 / (t - 1) ^ 2) t := by
      have ha := ((hasDerivAt_id t).sub_const (1 : ℝ)).inv htne
      have hb := ha.const_sub (1 / (x - 1))
      refine (hb.congr_of_eventuallyEq
        (Eventually.of_forall fun s => by simp [one_div])).congr_deriv ?_
      simp only [id]
      ring
    have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-(R x - R s)))
        (-(Real.exp (-(R x - R t)) * RDeriv t)) t := by
      have ha := ((((hasDerivAt_R' ht1).const_sub (R x)).neg).exp).const_sub 1
      refine ha.congr_deriv ?_
      have hneg : (-fun s => R x - R s) t = -(R x - R t) := rfl
      rw [hneg]
      ring
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hmono : MonotoneOn G (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht1 : 1 < t := hx.trans ht
    rw [(hderiv t ht.le).deriv]
    have hRt_le : R t ≤ R x := strictAntiOn_R.antitoneOn hx ht1 ht.le
    have hE_le : Real.exp (-(R x - R t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hRd_neg : RDeriv t < 0 := by
      have hQ := QDeriv_neg ht1
      rw [QDeriv_eq_RDeriv_div ht1] at hQ
      exact ((div_neg_iff.mp hQ).resolve_left (fun h => by linarith [h.2])).1
    have hstep1 : RDeriv t ≤ Real.exp (-(R x - R t)) * RDeriv t := by nlinarith
    have hlog := log_sq_div_sq_sub_one_ge ht1
    have hRd_ge : 1 / t ^ 2 - 2 / (t ^ 2 - 1) ≤ RDeriv t := by
      unfold RDeriv
      linarith
    have hpos : 0 ≤ 1 / (t - 1) ^ 2 + (1 / t ^ 2 - 2 / (t ^ 2 - 1)) := by
      have ht0 : 0 < t := by linarith
      have ht1p : 0 < t - 1 := by linarith
      have ht21 : 0 < t ^ 2 - 1 := by nlinarith
      have heq : 1 / (t - 1) ^ 2 + (1 / t ^ 2 - 2 / (t ^ 2 - 1)) =
          (2 * t ^ 2 - t + 1) / (t ^ 2 * (t - 1) ^ 2 * (t + 1)) := by
        have ht1ne : t - 1 ≠ 0 := ht1p.ne'
        have htne : t ≠ 0 := ht0.ne'
        have htpne : t + 1 ≠ 0 := by linarith
        have hsqne : t ^ 2 - 1 ≠ 0 := ht21.ne'
        field_simp
        ring
      rw [heq]
      have hnum : 0 < 2 * t ^ 2 - t + 1 := by nlinarith
      have hden : 0 < t ^ 2 * (t - 1) ^ 2 * (t + 1) := by positivity
      positivity
    linarith
  have hG0 : 0 ≤ G y := by
    have hle := hmono (mem_Ici.mpr le_rfl) hxy hxy
    have hGx : G x = 0 := by simp [hG]
    linarith
  -- Convert `G y ≥ 0` into the target inequality.
  set E := Real.exp (R x - R y) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  have hEinv : Real.exp (-(R x - R y)) = E⁻¹ := Real.exp_neg _
  have hx1 : 0 < x - 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hy0 : 0 < y := by linarith
  have hden : 0 < x + E - 1 := by linarith
  have hG1 : 1 - E⁻¹ ≤ 1 / (x - 1) - 1 / (y - 1) := by
    simp only [hG, hEinv] at hG0
    linarith
  have hcross : (E - 1) * (x - 1) * (y - 1) ≤ E * (y - x) := by
    have h1 : 1 - E⁻¹ = (E - 1) / E := by field_simp
    have h2 : 1 / (x - 1) - 1 / (y - 1) = (y - x) / ((x - 1) * (y - 1)) := by
      field_simp
      ring
    rw [h1, h2, div_le_div_iff₀ hEpos (mul_pos hx1 hy1)] at hG1
    linarith
  have hrew : 1 - 1 / y = (y - 1) / y := by field_simp
  rw [hrew, mul_div_assoc', div_le_div_iff₀ hden hy0]
  nlinarith

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
