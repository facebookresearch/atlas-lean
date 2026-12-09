/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQContinuumGrid
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Per-cell estimates for the log CDF of a finite triangular grid

Four inequalities for comparing a finite triangular grid with its continuum expression, one cell
or one log term at a time. With `L(v, d) = triangularLogTerm v d = log(1 + (exp d - 1)/v)`:

* `div_le_triangularLogTerm`: `d / v ≤ L(v, d)` for `v ≥ 1` and every real `d`;
* `triangularLogTerm_le`: `L(v, d) ≤ exp D · d / v` for `v > 0` and `0 ≤ d ≤ D`;
* `Q_sub_le_R_sub_le`: `a (Q a - Q b) ≤ R a - R b ≤ b (Q a - Q b)` for `1 < a ≤ b`;
* `R_sub_le_of_ge`: `R v - R w ≤ (2 / (a² - 1)) (w - v)` for `1 < a ≤ v ≤ w`.

Each bounds a single log term or the change of `R` over a single interval. None of them sums the
errors over a grid, and this module proves no convergence result for the grid objective.
-/

@[expose] public section

open Real Set Filter Topology Finset

namespace MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

/-- For `v ≥ 1` and every real `d`, `d / v ≤ triangularLogTerm v d = log(1 + (exp d - 1)/v)`.
The restriction on `v` is needed: at `v = 1/2` and `d = log 2` the left side is `log 4` and the
right side is `log 3`. -/
lemma div_le_triangularLogTerm {v d : ℝ} (hv : 1 ≤ v) : d / v ≤ triangularLogTerm v d := by
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hs : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  rcases convexOn_exp with ⟨_, hconv⟩
  have h := hconv (x := d) (y := 0) (Set.mem_univ d) (Set.mem_univ (0 : ℝ))
    (a := v⁻¹) (b := 1 - v⁻¹) (inv_nonneg.mpr hv0.le) (sub_nonneg.mpr hs) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have he : v⁻¹ * Real.exp d + (1 - v⁻¹) = 1 + (Real.exp d - 1) / v := by
    rw [div_eq_mul_inv]
    ring
  have hd : v⁻¹ * d = d / v := by rw [div_eq_mul_inv, mul_comm]
  rw [he, hd] at h
  have hpos : 0 < 1 + (Real.exp d - 1) / v := (Real.exp_pos _).trans_le h
  have hlog := Real.strictMonoOn_log.monotoneOn (Real.exp_pos (d / v)) hpos h
  simpa [triangularLogTerm, Real.log_exp] using hlog

/-- For `v > 0` and `0 ≤ d ≤ D`, `triangularLogTerm v d ≤ exp D * (d / v)`. This bounds one log
term; the same factor `exp D` serves every increment `d ∈ [0, D]`. -/
lemma triangularLogTerm_le {v d D : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hD : d ≤ D) :
    triangularLogTerm v d ≤ Real.exp D * (d / v) := by
  have he : 0 ≤ Real.exp d - 1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr hd)
  have hpos : 0 < 1 + (Real.exp d - 1) / v :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg he hv.le)
  have h := Real.log_le_sub_one_of_pos hpos
  have h₁ : 1 - Real.exp (-d) ≤ d := by linarith [Real.add_one_le_exp (-d)]
  have h₂ : Real.exp d - 1 ≤ Real.exp d * d := by
    have hm := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos d).le
    have heq : Real.exp d * Real.exp (-d) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_sub, mul_one, heq] at hm
    exact hm
  calc
    triangularLogTerm v d ≤ (Real.exp d - 1) / v := by unfold triangularLogTerm; linarith
    _ ≤ (Real.exp d * d) / v := div_le_div_of_nonneg_right h₂ hv.le
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD) (div_nonneg hd hv.le)

/-- For `1 < a ≤ b`, the drop of `R` over `[a, b]` lies between the endpoint multiples of the drop
of `Q`: `a * (Q a - Q b) ≤ R a - R b` and `R a - R b ≤ b * (Q a - Q b)`. -/
lemma Q_sub_le_R_sub_le {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    a * (Q a - Q b) ≤ R a - R b ∧ R a - R b ≤ b * (Q a - Q b) := by
  have hd (c : ℝ) {x : ℝ} (hx : 1 < x) :
      HasDerivAt (fun x => R x - c * Q x) (x * QDeriv x - c * QDeriv x) x :=
    (hasDerivAt_R hx).sub ((hasDerivAt_Q hx).const_mul c)
  have hc (c : ℝ) : ContinuousOn (fun x => R x - c * Q x) (Set.Icc a b) :=
    fun _ hx => (hd c (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hdiff (c : ℝ) : DifferentiableOn ℝ (fun x => R x - c * Q x) (interior (Set.Icc a b)) :=
    fun _ hx => (hd c (ha.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
  have hl := antitoneOn_of_deriv_nonpos (convex_Icc a b) (hc a) (hdiff a) (by
    intro x hx
    have hxi := interior_subset hx
    rw [(hd a (ha.trans_le hxi.1)).deriv]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxi.1)
      (QDeriv_neg (ha.trans_le hxi.1)).le])
  have hu := monotoneOn_of_deriv_nonneg (convex_Icc a b) (hc b) (hdiff b) (by
    intro x hx
    have hxi := interior_subset hx
    rw [(hd b (ha.trans_le hxi.1)).deriv]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxi.2)
      (QDeriv_neg (ha.trans_le hxi.1)).le])
  constructor
  · linarith [hl ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]
  · linarith [hu ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab]

/-- For `1 < a ≤ v ≤ w`, the drop of `R` between the prices `v` and `w` is at most
`(2 / (a ^ 2 - 1)) * (w - v)`. This is a bound on a finite difference of `R`, uniform over prices
at least `a`. -/
lemma R_sub_le_of_ge {a v w : ℝ} (ha : 1 < a) (hav : a ≤ v) (hvw : v ≤ w) :
    R v - R w ≤ (2 / (a ^ 2 - 1)) * (w - v) := by
  let c : ℝ := 2 / (a ^ 2 - 1)
  have hda : 0 < a ^ 2 - 1 := by nlinarith
  have hd {x : ℝ} (hx : a ≤ x) :
      HasDerivAt (fun x => R x + c * x) (RDeriv x + c) x :=
    (hasDerivAt_R' (ha.trans_le hx)).add ((hasDerivAt_id x).const_mul c) |>.congr_deriv (by simp)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x (hx : x ∈ Ici a) => (hd hx).continuousAt.continuousWithinAt)
    (fun x (hx : x ∈ interior (Ici a)) =>
      (hd (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (by
      intro x hx
      have hxa : a ≤ x := interior_subset hx
      rw [(hd hxa).deriv, RDeriv]
      have hx1 : 1 < x := ha.trans_le hxa
      have hdx : 0 < x ^ 2 - 1 := by nlinarith
      have hl : 0 ≤ Real.log (x ^ 2 / (x ^ 2 - 1)) := Real.log_nonneg (by
        rw [le_div_iff₀ hdx]; linarith)
      have hc : 2 / (x ^ 2 - 1) ≤ c := by
        unfold c
        apply div_le_div_of_nonneg_left (by norm_num) hda
        nlinarith [mul_nonneg (sub_nonneg.mpr hxa) (show 0 ≤ x + a by linarith)]
      linarith)
  linarith [hmono hav (hav.trans hvw) hvw]

end MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
