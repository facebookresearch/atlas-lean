/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.ExtensionScan
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Piecewise

/-!
# Strict monotonicity and asymptotics of the positive-excess score

For each fixed positive mean `l`, the positive-excess score `score l` is strictly increasing
and bijective from `(0,∞)` onto `(0,∞)`, and `score l t / (l * t * log t)` tends to one at
positive infinity.

E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012), 908–933,
Sections 2–3, https://doi.org/10.1214/12-EJS698.
-/

@[expose] public section

namespace ProbabilityTheory.RootedExtension

open Filter Real
open ProbabilityTheory.PoissonBinomial (rate)
open scoped Topology

private theorem one_lt_switchPoint (l : ℝ) (hl : 0 < l) : 1 < switchPoint l := by
  unfold switchPoint
  have h : (0 : ℝ) < (1 + sqrt (1 + 16 * π * l)) / (4 * π * l) := by positivity
  linarith

private theorem switchPoint_sub_one_eq (l : ℝ) :
    switchPoint l - 1 = (1 + sqrt (1 + 16 * π * l)) / (4 * π * l) := by
  unfold switchPoint
  ring

private theorem one_lt_sqrt_one_add (l : ℝ) (hl : 0 < l) :
    1 < sqrt (1 + 16 * π * l) := by
  have hpi : 0 < π := Real.pi_pos
  have hpos : (0 : ℝ) < 16 * π * l := by positivity
  rw [Real.lt_sqrt zero_le_one]
  norm_num only [one_pow]
  linarith

private theorem switchPoint_sq (l : ℝ) (hl : 0 < l) :
    2 * π * l * (switchPoint l - 1) ^ 2 = switchPoint l + 1 := by
  have hpi : 0 < π := Real.pi_pos
  have h4 : (0 : ℝ) < 4 * π * l := by positivity
  have hA : (4 : ℝ) * π * l ≠ 0 := ne_of_gt h4
  unfold switchPoint
  set r : ℝ := sqrt (1 + 16 * π * l) with hr_def
  have hr : r ^ 2 = 1 + 16 * π * l := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  field_simp
  nlinarith [hr]

private theorem prefactor_pos_of_pos (l t : ℝ) (hl : 0 < l) (ht : 0 < t) :
    0 < prefactor l t := by
  unfold prefactor
  split_ifs with h
  · exact zero_lt_one
  · have h1 : 1 < switchPoint l := one_lt_switchPoint l hl
    have h2 : (0 : ℝ) < t - 1 := sub_pos.mpr (h1.trans (lt_of_not_ge h))
    positivity

private theorem prefactor_lt_one_of_switch_lt (l t : ℝ) (hl : 0 < l)
    (ht : switchPoint l < t) : prefactor l t < 1 := by
  have hs : 1 < switchPoint l := one_lt_switchPoint l hl
  have ht1 : 1 < t := hs.trans ht
  have hpos : (0 : ℝ) < t - 1 := by linarith
  have h2pl : (0 : ℝ) < 2 * π * l := by positivity
  have hq : t + 1 < 2 * π * l * (t - 1) ^ 2 := by
    have hsw := switchPoint_sq l hl
    have hsub : (0 : ℝ) < t - switchPoint l := sub_pos.mpr ht
    have hr := one_lt_sqrt_one_add l hl
    have hA : (4 : ℝ) * π * l ≠ 0 := ne_of_gt (by positivity)
    have h2 : (2 : ℝ) * π * l * (switchPoint l - 1)
        = (1 + sqrt (1 + 16 * π * l)) / 2 := by
      rw [switchPoint_sub_one_eq]
      field_simp
      ring
    have huv : 2 * (switchPoint l - 1) < (t - 1) + (switchPoint l - 1) := by linarith
    have hA2 : 2 * π * l * (2 * (switchPoint l - 1))
        = 2 * (2 * π * l * (switchPoint l - 1)) := by ring
    have hmul := mul_lt_mul_of_pos_left huv h2pl
    have h2r : (1 : ℝ) + 1 < 1 + sqrt (1 + 16 * π * l) := by linarith
    have hbig : (2 : ℝ) < 2 * π * l * ((t - 1) + (switchPoint l - 1)) := by
      linarith [hmul, h2, h2r, hA2]
    have hfactor : 2 * π * l * (t - 1) ^ 2 - (t + 1)
        = (t - switchPoint l) * (2 * π * l * ((t - 1) + (switchPoint l - 1)) - 1)
          + (2 * π * l * (switchPoint l - 1) ^ 2 - (switchPoint l + 1)) := by ring
    have hprod : (0 : ℝ) < (t - switchPoint l)
        * (2 * π * l * ((t - 1) + (switchPoint l - 1)) - 1) :=
      mul_pos hsub (by linarith)
    linarith [hfactor, hsw, hprod]
  unfold prefactor
  rw [ite_eq_right (not_le.mpr ht)]
  rw [div_lt_one (by positivity : (0 : ℝ) < sqrt (2 * π * l) * (t - 1))]
  have hsq : sqrt (2 * π * l) * (t - 1) = sqrt (2 * π * l * (t - 1) ^ 2) := by
    rw [Real.sqrt_mul (le_of_lt h2pl), Real.sqrt_sq (le_of_lt hpos)]
  rw [hsq]
  exact Real.sqrt_lt_sqrt (by positivity) hq

private theorem score_eq_rate_of_le_switch (l t : ℝ) (h : t ≤ switchPoint l) :
    score l t = rate l t := by
  unfold score prefactor
  rw [ite_eq_left h, Real.log_one, sub_zero]

private theorem score_eq_rate_add_correction (l t : ℝ) (hl : 0 < l)
    (ht : switchPoint l < t) :
    score l t
      = rate l t + (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
        + (1 / 2) * Real.log (2 * π * l)) := by
  have hs := one_lt_switchPoint l hl
  have ht1 : 1 < t := hs.trans ht
  have h1 : (0 : ℝ) < t + 1 := by linarith
  have h2 : (0 : ℝ) < t - 1 := by linarith
  have h3 : (0 : ℝ) < 2 * π * l := by positivity
  unfold score prefactor
  rw [ite_eq_right (not_le.mpr ht)]
  rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr h1))
    (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr h3)) (ne_of_gt h2))]
  rw [Real.log_mul (ne_of_gt (Real.sqrt_pos.mpr h3)) (ne_of_gt h2)]
  rw [Real.log_sqrt h1.le, Real.log_sqrt h3.le]
  ring

private theorem hasDerivAt_h (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t) - t) (Real.log (1 + x)) x := by
  have hne : (1 : ℝ) + x ≠ 0 := ne_of_gt (by linarith)
  have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x := (hasDerivAt_id' x).const_add 1
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := h1.log hne
  have hsub := (h1.mul hlog).sub (hasDerivAt_id' x)
  have heq : (1 : ℝ) * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1
      = Real.log (1 + x) := by
    field_simp
    ring
  rw [heq] at hsub
  exact hsub

private theorem continuousOn_h :
    ContinuousOn (fun t : ℝ => (1 + t) * Real.log (1 + t) - t) (Set.Ici 0) := by
  apply ContinuousOn.sub
  · apply ContinuousOn.mul
    · exact continuousOn_id.const_add 1
    · apply ContinuousOn.log
      · exact continuousOn_id.const_add 1
      · intro x hx
        have hx0 : (0 : ℝ) ≤ x := hx
        positivity
  · exact continuousOn_id

private theorem strictMonoOn_h :
    StrictMonoOn (fun t : ℝ => (1 + t) * Real.log (1 + t) - t) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_h
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : (0 : ℝ) < x := hx
  rw [(hasDerivAt_h x hx0).deriv]
  exact Real.log_pos (by linarith)

private theorem strictMonoOn_rate (l : ℝ) (hl : 0 < l) :
    StrictMonoOn (rate l) (Set.Ici 0) := by
  intro x hx y hy hxy
  have h := strictMonoOn_h hx hy hxy
  change l * ((1 + x) * Real.log (1 + x) - x) < l * ((1 + y) * Real.log (1 + y) - y)
  exact mul_lt_mul_of_pos_left h hl

private theorem hasDerivAt_k (x : ℝ) (hx : 1 < x) :
    HasDerivAt (fun t : ℝ => Real.log (t - 1) - (1 / 2) * Real.log (t + 1))
      (1 / (x - 1) - (1 / 2) * (1 / (x + 1))) x := by
  have hne1 : (x : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith)
  have hne2 : (x : ℝ) + 1 ≠ 0 := ne_of_gt (by linarith)
  have g1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have hlog1 : HasDerivAt (fun t : ℝ => Real.log (t - 1)) (1 / (x - 1)) x :=
    g1.log hne1
  have g2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have hlog2 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1 / (x + 1)) x :=
    g2.log hne2
  have hcm := HasDerivAt.const_mul (1 / 2) hlog2
  exact hlog1.sub hcm

private theorem continuousOn_k :
    ContinuousOn (fun t : ℝ => Real.log (t - 1) - (1 / 2) * Real.log (t + 1))
      (Set.Ioi 1) := by
  apply ContinuousOn.sub
  · apply ContinuousOn.log
    · exact continuousOn_id.sub continuousOn_const
    · intro x hx
      have hx1 : (1 : ℝ) < x := hx
      have : (0 : ℝ) < x - 1 := by linarith
      positivity
  · apply ContinuousOn.mul
    · exact continuousOn_const
    · apply ContinuousOn.log
      · exact continuousOn_id.add_const 1
      · intro x hx
        have hx1 : (1 : ℝ) < x := hx
        have : (0 : ℝ) < x + 1 := by linarith
        positivity

private theorem strictMonoOn_k :
    StrictMonoOn (fun t : ℝ => Real.log (t - 1) - (1 / 2) * Real.log (t + 1))
      (Set.Ioi 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 1) continuousOn_k
  intro x hx
  rw [interior_Ioi] at hx
  have hx1 : (1 : ℝ) < x := hx
  have h1 : (0 : ℝ) < x - 1 := by linarith
  have h2 : (0 : ℝ) < x + 1 := by linarith
  rw [(hasDerivAt_k x hx1).deriv]
  have heq : (1 : ℝ) / (x - 1) - (1 / 2) * (1 / (x + 1))
      = (x + 3) / (2 * (x - 1) * (x + 1)) := by
    field_simp
    ring
  rw [heq]
  positivity

private theorem strictMonoOn_score (l : ℝ) (hl : 0 < l) :
    StrictMonoOn (score l) (Set.Ioi 0) := by
  have hs : 1 < switchPoint l := one_lt_switchPoint l hl
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) := Set.Ioi_subset_Ici_self
  have hrate := (strictMonoOn_rate l hl).mono hsub0
  have hsub1 : Set.Ioi (switchPoint l) ⊆ Set.Ici (0 : ℝ) := by
    intro x hx
    have hx' : switchPoint l < x := hx
    have hx0 : (0 : ℝ) < x := lt_trans zero_lt_one (hs.trans hx')
    exact le_of_lt hx0
  have hsub2 : Set.Ioi (switchPoint l) ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    have hx' : switchPoint l < x := hx
    exact hs.trans hx'
  have hrate_s := (strictMonoOn_rate l hl).mono hsub1
  have hk_s := strictMonoOn_k.mono hsub2
  have hbranch : StrictMonoOn
      (fun t => rate l t + (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
        + (1 / 2) * Real.log (2 * π * l)))
      (Set.Ioi (switchPoint l)) := by
    intro a ha b hb hab
    have hr1 : rate l a < rate l b := hrate_s ha hb hab
    have hk1 : Real.log (a - 1) - (1 / 2) * Real.log (a + 1)
        < Real.log (b - 1) - (1 / 2) * Real.log (b + 1) := hk_s ha hb hab
    have hsum := add_lt_add hr1 hk1
    linarith [hsum]
  intro x hx y hy hxy
  by_cases hyle : y ≤ switchPoint l
  · have hrate_xy := hrate hx hy hxy
    rw [score_eq_rate_of_le_switch l x (le_trans hxy.le hyle),
      score_eq_rate_of_le_switch l y hyle]
    exact hrate_xy
  · have hylt : switchPoint l < y := lt_of_not_ge hyle
    by_cases hxle : x ≤ switchPoint l
    · have hx0 : (0 : ℝ) < x := hx
      have hy0 : (0 : ℝ) < y := hy
      have hs0 : (0 : ℝ) < switchPoint l := lt_trans zero_lt_one hs
      have hsm : switchPoint l ∈ Set.Ioi (0 : ℝ) := hs0
      have h1 : rate l x ≤ rate l (switchPoint l) := hrate.monotoneOn hx hsm hxle
      have h2 : rate l (switchPoint l) < rate l y := hrate hsm hy hylt
      have hexp := score_eq_rate_add_correction l y hl hylt
      have hlogneg : Real.log (prefactor l y) < 0 :=
        Real.log_neg (prefactor_pos_of_pos l y hl hy0)
          (prefactor_lt_one_of_switch_lt l y hl hylt)
      have hscore : score l y = rate l y - Real.log (prefactor l y) := rfl
      have heqx := score_eq_rate_of_le_switch l x hxle
      linarith [heqx, hexp, hscore, h1, h2, hlogneg]
    · have hxlt : switchPoint l < x := lt_of_not_ge hxle
      have hxm : x ∈ Set.Ioi (switchPoint l) := hxlt
      have hym : y ∈ Set.Ioi (switchPoint l) := hylt
      have hbr := hbranch hxm hym hxy
      rw [score_eq_rate_add_correction l x hl hxlt,
        score_eq_rate_add_correction l y hl hylt]
      exact hbr

private theorem continuousOn_prefactor (l : ℝ) (hl : 0 < l) :
    ContinuousOn (prefactor l) (Set.Ioi 0) := by
  have hs : 1 < switchPoint l := one_lt_switchPoint l hl
  have h2pl : (0 : ℝ) < 2 * π * l := by positivity
  unfold prefactor
  refine ContinuousOn.if ?hp ?hf ?hg
  · intro a ha
    have ha0 : (0 : ℝ) < a := ha.1
    have hmem : a ∈ ({switchPoint l} : Set ℝ) :=
      frontier_Iic_subset _ ha.2
    have ha_eq : a = switchPoint l := Set.mem_singleton_iff.mp hmem
    have hs1 : (0 : ℝ) < switchPoint l - 1 := by linarith
    have hsw := switchPoint_sq l hl
    have h2 : sqrt (2 * π * l * (switchPoint l - 1) ^ 2)
        = sqrt (2 * π * l) * (switchPoint l - 1) := by
      rw [Real.sqrt_mul (le_of_lt h2pl), Real.sqrt_sq (le_of_lt hs1)]
    have h3 : sqrt (2 * π * l * (switchPoint l - 1) ^ 2)
        = sqrt (switchPoint l + 1) := by
      rw [hsw]
    have hsqrt : sqrt (switchPoint l + 1)
        = sqrt (2 * π * l) * (switchPoint l - 1) := by
      rw [← h3]
      exact h2
    have hX : sqrt (2 * π * l) * (switchPoint l - 1) ≠ 0 := ne_of_gt (by positivity)
    rw [ha_eq]
    change (1 : ℝ) = sqrt (switchPoint l + 1)
      / (sqrt (2 * π * l) * (switchPoint l - 1))
    rw [hsqrt, div_self hX]
  · exact continuousOn_const
  · have hIoi : {t : ℝ | ¬ t ≤ switchPoint l} = Set.Ioi (switchPoint l) := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_Ioi, not_le]
    rw [hIoi, closure_Ioi]
    refine ContinuousOn.div ?hnum ?hden ?hne
    · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_id.add_const 1)
    · refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_const
      · exact continuousOn_id.sub continuousOn_const
    · intro t ht
      have htle : switchPoint l ≤ t := ht.2
      have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hs htle
      have ht10 : (0 : ℝ) < t - 1 := by linarith
      have hpos : (0 : ℝ) < sqrt (2 * π * l) * (t - 1) := by positivity
      exact ne_of_gt hpos

private theorem continuousOn_score (l : ℝ) (hl : 0 < l) :
    ContinuousOn (score l) (Set.Ioi 0) := by
  have hrate : ContinuousOn (rate l) (Set.Ioi 0) :=
    continuousOn_const.mul (continuousOn_h.mono Set.Ioi_subset_Ici_self)
  have hlog : ContinuousOn (fun t => Real.log (prefactor l t)) (Set.Ioi 0) :=
    (continuousOn_prefactor l hl).log
      (fun t ht => ne_of_gt (prefactor_pos_of_pos l t hl ht))
  exact hrate.sub hlog

private theorem rate_pos (l t : ℝ) (hl : 0 < l) (ht : 0 < t) : 0 < rate l t := by
  have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_refl 0
  have htm : t ∈ Set.Ici (0 : ℝ) := le_of_lt ht
  have hmono := strictMonoOn_h h0 htm ht
  have hh0 : (1 + (0 : ℝ)) * Real.log (1 + 0) - 0 = 0 := by simp
  have hpos_h : (0 : ℝ) < (1 + t) * Real.log (1 + t) - t := by
    simpa only [hh0] using hmono
  have hrate_eq : rate l t = l * ((1 + t) * Real.log (1 + t) - t) := rfl
  rw [hrate_eq]
  exact mul_pos hl hpos_h

private theorem score_pos (l t : ℝ) (hl : 0 < l) (ht : 0 < t) : 0 < score l t := by
  by_cases hle : t ≤ switchPoint l
  · rw [score_eq_rate_of_le_switch l t hle]
    exact rate_pos l t hl ht
  · have hlt : switchPoint l < t := lt_of_not_ge hle
    have hexp := score_eq_rate_add_correction l t hl hlt
    have hlogneg : Real.log (prefactor l t) < 0 :=
      Real.log_neg (prefactor_pos_of_pos l t hl ht)
        (prefactor_lt_one_of_switch_lt l t hl hlt)
    have hscore : score l t = rate l t - Real.log (prefactor l t) := rfl
    have hrate := rate_pos l t hl ht
    linarith [hexp, hscore, hlogneg, hrate]

private theorem exists_score_lt (l y : ℝ) (hl : 0 < l) (hy : 0 < y) :
    ∃ a ∈ Set.Ioi (0 : ℝ), score l a < y := by
  have hs : 1 < switchPoint l := one_lt_switchPoint l hl
  have hss : (0 : ℝ) < switchPoint l := lt_trans zero_lt_one hs
  have hc : (0 : ℝ) < switchPoint l / 2 := by linarith
  have hden : (0 : ℝ) < l * (switchPoint l / 2) + 1 := by
    have hlc : (0 : ℝ) < l * (switchPoint l / 2) := mul_pos hl hc
    linarith
  have hd : (0 : ℝ) < y / (l * (switchPoint l / 2) + 1) := by positivity
  set a : ℝ := min (switchPoint l / 2) (y / (l * (switchPoint l / 2) + 1)) with ha_def
  have ha_pos : (0 : ℝ) < a := by
    rw [ha_def]
    exact lt_min_iff.mpr ⟨hc, hd⟩
  have hac : a ≤ switchPoint l / 2 := by
    rw [ha_def]
    exact min_le_left _ _
  have had : a ≤ y / (l * (switchPoint l / 2) + 1) := by
    rw [ha_def]
    exact min_le_right _ _
  have has : a < switchPoint l := by
    have hhalf : switchPoint l / 2 < switchPoint l := by linarith
    exact lt_of_le_of_lt hac hhalf
  have hlt : l * (switchPoint l / 2) * (y / (l * (switchPoint l / 2) + 1)) < y := by
    have h1 : l * (switchPoint l / 2) * (y / (l * (switchPoint l / 2) + 1))
        = y * ((l * (switchPoint l / 2)) / (l * (switchPoint l / 2) + 1)) := by ring
    have h2 : (l * (switchPoint l / 2)) / (l * (switchPoint l / 2) + 1) < 1 := by
      rw [div_lt_one hden]
      linarith
    rw [h1]
    calc y * ((l * (switchPoint l / 2)) / (l * (switchPoint l / 2) + 1)) < y * 1 :=
            mul_lt_mul_of_pos_left h2 hy
      _ = y := mul_one y
  have ha0 : (0 : ℝ) ≤ a := le_of_lt ha_pos
  have hsq : a ^ 2 = a * a := pow_two a
  have e1 : a * a ≤ (switchPoint l / 2) * a := mul_le_mul_of_nonneg_right hac ha0
  have e2 : l * ((switchPoint l / 2) * a) ≤ l * ((switchPoint l / 2)
      * (y / (l * (switchPoint l / 2) + 1))) := by
    have hle : (switchPoint l / 2) * a ≤ (switchPoint l / 2)
        * (y / (l * (switchPoint l / 2) + 1)) :=
      mul_le_mul_of_nonneg_left had (le_of_lt hc)
    exact mul_le_mul_of_nonneg_left hle (le_of_lt hl)
  have e3 : l * (a * a) ≤ l * ((switchPoint l / 2) * a) :=
    mul_le_mul_of_nonneg_left e1 (le_of_lt hl)
  have e4 : l * ((switchPoint l / 2) * (y / (l * (switchPoint l / 2) + 1)))
      = l * (switchPoint l / 2) * (y / (l * (switchPoint l / 2) + 1)) := by ring
  have hfin : l * a ^ 2 < y := by
    rw [hsq]
    linarith [e3, e2, e4, hlt]
  have hlog_le : Real.log (1 + a) ≤ a := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + a by linarith)
    linarith [h]
  have h1pa : (0 : ℝ) ≤ 1 + a := by linarith
  have hle : (1 + a) * Real.log (1 + a) - a ≤ a ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le h1pa
    have hb : (1 + a) * a = a + a ^ 2 := by ring
    linarith [hmul, hb]
  have e5 : l * ((1 + a) * Real.log (1 + a) - a) ≤ l * (a ^ 2) :=
    mul_le_mul_of_nonneg_left hle (le_of_lt hl)
  have hrate_eq : rate l a = l * ((1 + a) * Real.log (1 + a) - a) := rfl
  refine ⟨a, ha_pos, ?_⟩
  rw [score_eq_rate_of_le_switch l a has.le, hrate_eq]
  linarith [e5, hfin]

private theorem tendsto_rate_atTop (l : ℝ) (hl : 0 < l) :
    Tendsto (rate l) atTop atTop := by
  have hid : (fun t : ℝ => t) ≤ᶠ[atTop] (fun t : ℝ => 1 + t) :=
    Eventually.of_forall fun t => le_add_of_nonneg_left zero_le_one
  have hid_top : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  have h1t : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
    tendsto_atTop_mono' _ hid hid_top
  have hlog : Tendsto (fun t : ℝ => Real.log (1 + t)) atTop atTop :=
    Real.tendsto_log_atTop.comp h1t
  have hev2 : ∀ᶠ t : ℝ in atTop, (2 : ℝ) ≤ Real.log (1 + t) :=
    hlog.eventually (eventually_ge_atTop 2)
  have hge : ∀ᶠ t : ℝ in atTop, l * (t + 2) ≤ rate l t := by
    refine (hev2.and (eventually_gt_atTop (0 : ℝ))).mono ?_
    intro t ht
    obtain ⟨ht2, ht0⟩ := ht
    have hmul : (2 : ℝ) * (1 + t) ≤ Real.log (1 + t) * (1 + t) :=
      mul_le_mul_of_nonneg_right ht2 (by linarith)
    have hc : Real.log (1 + t) * (1 + t) = (1 + t) * Real.log (1 + t) :=
      mul_comm _ _
    have hrate_eq : rate l t = l * ((1 + t) * Real.log (1 + t) - t) := rfl
    rw [hrate_eq]
    have e : l * (t + 2) = l * (2 * (1 + t) - t) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hl)
    linarith [hmul, hc]
  have hadd : (fun t : ℝ => t) ≤ᶠ[atTop] (fun t : ℝ => t + 2) :=
    Eventually.of_forall fun t => le_add_of_nonneg_right (show (0 : ℝ) ≤ 2 by norm_num)
  have hbase : Tendsto (fun t : ℝ => l * (t + 2)) atTop atTop :=
    (tendsto_atTop_mono' _ hadd hid_top).const_mul_atTop' hl
  exact tendsto_atTop_mono' _ hge hbase

private theorem tendsto_score_atTop (l : ℝ) (hl : 0 < l) :
    Tendsto (score l) atTop atTop := by
  have hs : 1 < switchPoint l := one_lt_switchPoint l hl
  have hge : ∀ᶠ t : ℝ in atTop, rate l t ≤ score l t := by
    refine (eventually_gt_atTop (switchPoint l)).mono ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans (lt_trans zero_lt_one hs) ht
    have hexp := score_eq_rate_add_correction l t hl ht
    have hloglt : Real.log (prefactor l t) < 0 :=
      Real.log_neg (prefactor_pos_of_pos l t hl ht0)
        (prefactor_lt_one_of_switch_lt l t hl ht)
    have hscore : score l t = rate l t - Real.log (prefactor l t) := rfl
    linarith [hexp, hscore, hloglt]
  exact tendsto_atTop_mono' _ hge (tendsto_rate_atTop l hl)

private theorem exists_lt_score (l y : ℝ) (hl : 0 < l) :
    ∃ b ∈ Set.Ioi (0 : ℝ), y < score l b := by
  have h1 := (tendsto_score_atTop l hl).eventually (eventually_gt_atTop y)
  have h0 := eventually_gt_atTop (0 : ℝ)
  have h := h1.and h0
  obtain ⟨b, hb1, hb0⟩ := h.exists
  exact ⟨b, hb0, hb1⟩

private theorem tendsto_one_div_log : Tendsto (fun t : ℝ => 1 / Real.log t) atTop (𝓝 0) := by
  have hl : (fun t : ℝ => 1 / Real.log t) =ᶠ[atTop] fun t : ℝ => (Real.log t)⁻¹ :=
    Eventually.of_forall fun t => one_div _
  have h : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  exact (tendsto_congr' hl).mpr h

private theorem tendsto_log_ratio (c : ℝ) :
    Tendsto (fun t : ℝ => Real.log (t + c) / Real.log t) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun t : ℝ => Real.log (t + c) - Real.log t) atTop (𝓝 0) :=
    Real.tendsto_log_comp_add_sub_log c
  have hlogTop : Tendsto (fun t : ℝ => Real.log t) atTop atTop :=
    Real.tendsto_log_atTop
  have hdiv : Tendsto (fun t : ℝ => (Real.log (t + c) - Real.log t) / Real.log t)
      atTop (𝓝 0) :=
    hdiff.div_atTop hlogTop
  have hev : (fun t : ℝ => Real.log (t + c) / Real.log t) =ᶠ[atTop]
      fun t : ℝ => 1 + (Real.log (t + c) - Real.log t) / Real.log t := by
    refine (eventually_gt_atTop (1 : ℝ)).mono ?_
    intro t ht
    have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
    field_simp
    ring
  have hmain : Tendsto (fun t : ℝ => 1 + (Real.log (t + c) - Real.log t) / Real.log t)
      atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 + (Real.log (t + c) - Real.log t) / Real.log t)
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hdiv
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

private theorem tendsto_add_one_div : Tendsto (fun t : ℝ => (1 + t) / t) atTop (𝓝 1) := by
  have hev : (fun t : ℝ => (1 + t) / t) =ᶠ[atTop] fun t : ℝ => 1 + 1 / t := by
    refine (eventually_gt_atTop (0 : ℝ)).mono ?_
    intro t ht
    have htn : (t : ℝ) ≠ 0 := ne_of_gt ht
    change (1 + t) / t = 1 + 1 / t
    rw [add_div, div_self htn]
    exact add_comm _ _
  have h1t : Tendsto (fun t : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h1div : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hmain : Tendsto (fun t : ℝ => 1 + 1 / t) atTop (𝓝 1) := by
    have h := h1t.add h1div
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

private theorem tendsto_T1 (l : ℝ) (hl : 0 < l) :
    Tendsto (fun t : ℝ => Real.log (t - 1) / (l * t * Real.log t)) atTop (𝓝 0) := by
  have hlogm : Tendsto (fun t : ℝ => Real.log (t - 1) / Real.log t) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using tendsto_log_ratio (-1)
  have hev : (fun t : ℝ => Real.log (t - 1) / (l * t * Real.log t)) =ᶠ[atTop]
      fun t : ℝ => (1 / l) * (Real.log (t - 1) / Real.log t) * (1 / t) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
    have hl0 : (l : ℝ) ≠ 0 := ne_of_gt hl
    have ht0' : (t : ℝ) ≠ 0 := ne_of_gt ht0
    field_simp
  have h1div : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hmain : Tendsto
      (fun t : ℝ => (1 / l) * (Real.log (t - 1) / Real.log t) * (1 / t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => (1 / l) * (Real.log (t - 1) / Real.log t) * (1 / t))
        atTop (𝓝 (((1 / l) * 1) * 0)) :=
      (tendsto_const_nhds.mul hlogm).mul h1div
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

private theorem tendsto_T2 (l : ℝ) (hl : 0 < l) :
    Tendsto (fun t : ℝ => ((1 / 2) * Real.log (t + 1)) / (l * t * Real.log t)) atTop
      (𝓝 0) := by
  have hlogp := tendsto_log_ratio 1
  have hev : (fun t : ℝ => ((1 / 2) * Real.log (t + 1)) / (l * t * Real.log t)) =ᶠ[atTop]
      fun t : ℝ => (1 / (2 * l)) * (Real.log (t + 1) / Real.log t) * (1 / t) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
    have hl0 : (l : ℝ) ≠ 0 := ne_of_gt hl
    have ht0' : (t : ℝ) ≠ 0 := ne_of_gt ht0
    field_simp
  have h1div : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hmain : Tendsto
      (fun t : ℝ => (1 / (2 * l)) * (Real.log (t + 1) / Real.log t) * (1 / t)) atTop
      (𝓝 0) := by
    have h : Tendsto
        (fun t : ℝ => (1 / (2 * l)) * (Real.log (t + 1) / Real.log t) * (1 / t)) atTop
        (𝓝 (((1 / (2 * l)) * 1) * 0)) :=
      (tendsto_const_nhds.mul hlogp).mul h1div
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

private theorem tendsto_T3 (l : ℝ) (hl : 0 < l) :
    Tendsto (fun t : ℝ => ((1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t))
      atTop (𝓝 0) := by
  have hev : (fun t : ℝ => ((1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t))
      =ᶠ[atTop] fun t : ℝ => (((1 / 2) * Real.log (2 * π * l)) / l) * (1 / t)
        * (1 / Real.log t) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
    have hl0 : (l : ℝ) ≠ 0 := ne_of_gt hl
    have ht0' : (t : ℝ) ≠ 0 := ne_of_gt ht0
    field_simp
  have h1div : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  have hmain : Tendsto
      (fun t : ℝ => (((1 / 2) * Real.log (2 * π * l)) / l) * (1 / t)
        * (1 / Real.log t)) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => (((1 / 2) * Real.log (2 * π * l)) / l) * (1 / t)
        * (1 / Real.log t)) atTop (𝓝 (((((1 / 2) * Real.log (2 * π * l)) / l) * 0) * 0)) :=
      (tendsto_const_nhds.mul h1div).mul tendsto_one_div_log
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

private theorem tendsto_E2 (l : ℝ) (hl : 0 < l) :
    Tendsto (fun t : ℝ => (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
      + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)) atTop (𝓝 0) := by
  have hev : (fun t : ℝ => (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
      + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)) =ᶠ[atTop]
      fun t : ℝ => Real.log (t - 1) / (l * t * Real.log t)
        - ((1 / 2) * Real.log (t + 1)) / (l * t * Real.log t)
        + ((1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t) := by
    refine Eventually.of_forall fun t => ?_
    change (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
      + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)
      = Real.log (t - 1) / (l * t * Real.log t)
        - ((1 / 2) * Real.log (t + 1)) / (l * t * Real.log t)
        + ((1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)
    rw [add_div, sub_div]
  have hmain : Tendsto (fun t : ℝ => Real.log (t - 1) / (l * t * Real.log t)
      - ((1 / 2) * Real.log (t + 1)) / (l * t * Real.log t)
      + ((1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)) atTop (𝓝 0) := by
    have h := ((tendsto_T1 l hl).sub (tendsto_T2 l hl)).add (tendsto_T3 l hl)
    simpa using h
  exact (tendsto_congr' hev).mpr hmain

/-- **Strict monotonicity, bijectivity and growth of the positive-excess score.** For each fixed
positive mean $l$, the *positive-excess* score is strictly increasing and bijective from
$(0,\infty)$ onto $(0,\infty)$. Its ratio to $l\,t\log t$, as a function of the excess $t$, tends
to one at positive infinity. No monotonicity is requested on negative excesses. -/
public theorem strictMonoOn_and_bijOn_and_tendsto_score (l : ℝ) (hl : 0 < l) :
    StrictMonoOn (score l) (Set.Ioi 0) ∧ Set.BijOn (score l) (Set.Ioi 0) (Set.Ioi 0) ∧
      Tendsto (fun t => score l t / (l * t * log t)) atTop (𝓝 1)
    := by
  refine ⟨strictMonoOn_score l hl, ?_, ?_⟩
  · refine ⟨?_, (strictMonoOn_score l hl).injOn, ?_⟩
    · intro t ht
      exact score_pos l t hl ht
    · intro y hy
      obtain ⟨a, ha0, has⟩ := exists_score_lt l y hl hy
      obtain ⟨b, hb0, hbs⟩ := exists_lt_score l y hl
      have hab : a < b := by
        by_contra hcon
        have hba : b ≤ a := le_of_not_gt hcon
        have hle := (strictMonoOn_score l hl).monotoneOn hb0 ha0 hba
        linarith [has, hbs, hle]
      have hsubI : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
        intro t ht
        have ha0' : (0 : ℝ) < a := ha0
        have hat : a ≤ t := ht.1
        exact lt_of_lt_of_le ha0' hat
      have hcont : ContinuousOn (score l) (Set.Icc a b) :=
        (continuousOn_score l hl).mono hsubI
      have hmem : y ∈ Set.Ioo (score l a) (score l b) := ⟨has, hbs⟩
      have hsub := intermediate_value_Ioo hab.le hcont
      obtain ⟨t, htm, hteq⟩ := hsub hmem
      have ha0' : (0 : ℝ) < a := ha0
      have ht0 : (0 : ℝ) < t := lt_trans ha0' htm.1
      exact ⟨t, ht0, hteq⟩
  · have hM : Tendsto (fun t : ℝ => ((1 + t) / t) * (Real.log (t + 1) / Real.log t))
        atTop (𝓝 1) := by
      have h := tendsto_add_one_div.mul (tendsto_log_ratio 1)
      simpa using h
    have hE1 : Tendsto (fun t : ℝ => (1 : ℝ) / Real.log t) atTop (𝓝 0) :=
      tendsto_one_div_log
    have hE2 := tendsto_E2 l hl
    have hcombo : Tendsto (fun t : ℝ => ((1 + t) / t) * (Real.log (t + 1) / Real.log t)
        - 1 / Real.log t + (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
          + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)) atTop (𝓝 1) := by
      have h := (hM.sub hE1).add hE2
      simpa using h
    have hev : (fun t => score l t / (l * t * log t)) =ᶠ[atTop]
        fun t : ℝ => ((1 + t) / t) * (Real.log (t + 1) / Real.log t)
          - 1 / Real.log t + (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
            + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t) := by
      refine (eventually_gt_atTop (switchPoint l)).mono ?_
      intro t ht
      have hs := one_lt_switchPoint l hl
      have ht1 : (1 : ℝ) < t := hs.trans ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht1
      have hlogt : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
      have hl0 : (l : ℝ) ≠ 0 := ne_of_gt hl
      have ht0' : (t : ℝ) ≠ 0 := ne_of_gt ht0
      have hexp := score_eq_rate_add_correction l t hl ht
      have hrate_eq : rate l t = l * ((1 + t) * Real.log (1 + t) - t) := rfl
      change score l t / (l * t * Real.log t)
        = ((1 + t) / t) * (Real.log (t + 1) / Real.log t)
          - 1 / Real.log t + (Real.log (t - 1) - (1 / 2) * Real.log (t + 1)
            + (1 / 2) * Real.log (2 * π * l)) / (l * t * Real.log t)
      rw [hexp, hrate_eq, add_comm (1 : ℝ) t]
      field_simp
    exact (tendsto_congr' hev).mpr hcombo

end ProbabilityTheory.RootedExtension
