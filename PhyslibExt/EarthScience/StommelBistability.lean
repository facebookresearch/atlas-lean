/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StommelFlow
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bistability and quasistatic hysteresis in the reduced Stommel model

## i. Overview

The equilibrium classification determines the frozen branches. The signed drift
between successive roots determines which ones attract forward trajectories.

## ii. Key results

`EarthScience.stommel_bistability_saddle_node_hysteresis` proves the regime split
and computes the four limiting values selected at the switching thresholds.

## iii. References

See the sources in the theorem below for the two-box model. The stability and
branch calculations here are derived from its reduced scalar equation.
-/

@[expose] public section

namespace EarthScience

open Filter Topology Set Stommel

private noncomputable def balance (l y : ℝ) := y * (1 + l * |1 - y|)

private lemma balanceDeriv {l y : ℝ} (hy : y ≠ 1) :
    HasDerivAt (balance l) (if y < 1 then 1 + l - 2 * l * y else 1 - l + 2 * l * y) y := by
  rcases lt_or_gt_of_ne hy with h | h
  · rw [ite_eq_left h]
    have d := (hasDerivAt_id' y).mul
      ((((hasDerivAt_id' y).const_sub 1).const_mul l).const_add 1)
    apply (d.congr_deriv (by ring)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with z hz
    simp only [balance, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hz)), Pi.mul_apply]
  · rw [ite_eq_right h.not_gt]
    have d := (hasDerivAt_id' y).mul
      ((((hasDerivAt_id' y).sub_const 1).const_mul l).const_add 1)
    apply (d.congr_deriv (by ring)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp only [balance, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hz)), neg_sub, Pi.mul_apply]

private lemma increasing {l : ℝ} (hl : 0 < l) (small : l ≤ 1) :
    StrictMonoOn (balance l) (Ici 0) := by
  have left (x y : ℝ) (h : x < y) (hy : y ≤ 1) : balance l x < balance l y := by
    have hpos : 0 < 1 + l - l * (x + y) := by
      linarith only [small, mul_pos hl (by linarith : 0 < 2 - (x + y))]
    unfold balance
    rw [abs_of_nonneg (sub_nonneg.mpr (h.le.trans hy)), abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith only [mul_pos (sub_pos.mpr h) hpos]
  have right (x y : ℝ) (h : x < y) (hx : 1 ≤ x) : balance l x < balance l y := by
    have hpos : 0 < 1 + l * (x + y - 1) := by
      have : 0 < x + y - 1 := by linarith
      positivity
    unfold balance
    rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr (hx.trans h.le))]
    linarith only [mul_pos (sub_pos.mpr h) hpos]
  intro x _ y _ h
  rcases le_or_gt y 1 with hy | hy
  · exact left x y h hy
  rcases le_or_gt 1 x with hx | hx
  · exact right x y h hx
  exact (left x 1 hx le_rfl).trans (right 1 y hy le_rfl)

private lemma balance_ge {l y : ℝ} (hl : 0 < l) (hy : 0 ≤ y) : y ≤ balance l y := by
  unfold balance
  nlinarith only [mul_nonneg hy (mul_nonneg hl.le (abs_nonneg (1 - y)))]

private lemma corner {l : ℝ} (hl : 1 < l) :
    lowerRoot l 1 = 1 / l ∧ upperRoot l 1 = 1 ∧ halineRoot l 1 = 1 ∧
    1 / l < turningPoint l := by
  have h : 0 < l := by linarith
  have a : Real.sqrt ((1 + l) ^ 2 - 4 * l * 1) = l - 1 := by
    rw [show (1 + l) ^ 2 - 4 * l * 1 = (l - 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have b : Real.sqrt ((l - 1) ^ 2 + 4 * l * 1) = l + 1 := by
    rw [show (l - 1) ^ 2 + 4 * l * 1 = (l + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  unfold lowerRoot upperRoot halineRoot turningPoint
  rw [a, b]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> linarith

private lemma lowerAttracts {l m : ℝ} (hl : 1 < l) (hm : 0 ≤ m) (lt : m < foldForcing l) :
    lowerRoot l m < 1 ∧ Attracting l m (lowerRoot l m) := by
  have h : 0 < l := by linarith
  have root : drift l m (lowerRoot l m) = 0 :=
    (stommel_equilibria_iff h hm).mpr (Or.inl ⟨lt.le, Or.inr hl, rfl⟩)
  have pos : 0 ≤ lowerRoot l m := by
    by_contra! neg
    unfold drift at root
    linarith only [hm, root, mul_neg_of_neg_of_pos neg
      (show 0 < 1 + l * |1 - lowerRoot l m| by positivity)]
  have discr : 0 < (1 + l) ^ 2 - 4 * l * m := by
    rw [foldForcing, lt_div_iff₀ (by positivity)] at lt
    linarith
  have yc : lowerRoot l m < turningPoint l :=
    (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * l)).mpr
      (sub_lt_self _ (Real.sqrt_pos.2 discr))
  have side := yc.trans (stommel_fold_derivatives hl).2.1
  have d := (balanceDeriv (l := l) side.ne).const_sub m
  rw [ite_eq_left side] at d
  rw [turningPoint, lt_div_iff₀ (by positivity)] at yc
  exact ⟨side, attracting_of_deriv_neg pos root d (by linarith only [yc])⟩

private lemma highAttracts {l m : ℝ} (hl : 0 < l) (hm : 1 < m) :
    1 < halineRoot l m ∧ Attracting l m (halineRoot l m) := by
  have h : 0 ≤ m := by linarith
  have root : drift l m (halineRoot l m) = 0 :=
    (stommel_equilibria_iff hl h).mpr (Or.inr (Or.inr ⟨hm.le, rfl⟩))
  have side : 1 < halineRoot l m := by
    rw [halineRoot, lt_div_iff₀ (by positivity)]
    have e : l + 1 < Real.sqrt ((l - 1) ^ 2 + 4 * l * m) := by
      rw [Real.lt_sqrt (by positivity)]
      nlinarith
    linarith only [e]
  have d := (balanceDeriv (l := l) side.ne').const_sub m
  rw [ite_eq_right side.not_gt] at d
  exact ⟨side, attracting_of_deriv_neg (by linarith) root d (by nlinarith only [hl, side])⟩

private lemma foldUnstable {l : ℝ} (hl : 1 < l) :
    ¬ Stable l (foldForcing l) (turningPoint l) := by
  obtain ⟨lo, hi, hm, _, _, eqn, _⟩ := stommel_fold_derivatives hl
  have h : 0 < l := by linarith
  apply unstable_of_right h (by linarith) (by linarith) (show 0 < 1 - turningPoint l by linarith)
  intro y hy top
  have hf : drift l (foldForcing l) y = l * (y - turningPoint l) ^ 2 := by
    rw [drift, abs_of_nonneg (by linarith), foldForcing, turningPoint]
    field_simp
    ring
  rw [hf]
  exact mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hy.ne'))

private lemma twoStable {l m : ℝ} (hl : 0 < l) (hm : 0 ≤ m) :
    (∃ a b : ℝ, a < 1 ∧ 1 < b ∧ Attracting l m a ∧ Attracting l m b) ↔
      1 < l ∧ 1 < m ∧ m < foldForcing l := by
  constructor
  · rintro ⟨a, b, ha, hb, sa, sb⟩
    have h : 1 < m := by
      have e := sb.2.1
      unfold drift at e
      exact hb.trans_le ((balance_ge hl sb.1).trans_eq (sub_eq_zero.mp e).symm)
    have big : 1 < l := by
      by_contra! small
      have e := sa.2.1
      unfold drift at e
      have t := increasing hl small (show a ∈ Ici 0 from sa.1)
        (show (1 : ℝ) ∈ Ici 0 from zero_le_one) ha
      change balance l a < balance l 1 at t
      rw [show balance l 1 = 1 by simp [balance]] at t
      exact h.not_ge ((sub_eq_zero.mp e).trans_le t.le)
    have bound : m ≤ foldForcing l := by
      rcases (stommel_equilibria_iff hl hm).mp sa.2.1 with ⟨d, _⟩ | ⟨d, _⟩ | ⟨_, e⟩
      · exact d
      · exact d
      · exact (ha.not_ge (e.symm ▸ (highAttracts hl h).1.le)).elim
    refine ⟨big, h, bound.lt_of_ne ?_⟩
    intro same
    subst m
    obtain ⟨_, _, _, low, up, _⟩ := stommel_fold_derivatives big
    have eq : a = turningPoint l := by
      rcases (stommel_equilibria_iff hl hm).mp sa.2.1 with ⟨_, _, e⟩ | ⟨_, _, _, e⟩ | ⟨_, e⟩
      · exact e.trans low
      · exact e.trans up
      · exact (ha.not_ge ((highAttracts hl h).1.le.trans_eq e.symm)).elim
    exact foldUnstable big (eq ▸ sa.2.2.1)
  · rintro ⟨big, high, low⟩
    obtain ⟨a, sa⟩ := lowerAttracts big hm low
    obtain ⟨b, sb⟩ := highAttracts hl high
    exact ⟨_, _, a, b, sa, sb⟩

private lemma weakRegime {l m : ℝ} (hl : 0 < l) (hm : 0 ≤ m) (small : l ≤ 1) :
    (∀ y ∈ Ico (0 : ℝ) 1, HasDerivAt (balance l) (1 + l - 2 * l * y) y ∧
      1 - l < 1 + l - 2 * l * y ∧ 0 ≤ 1 - l) ∧
    (∀ y ∈ Ioi (1 : ℝ), HasDerivAt (balance l) (1 - l + 2 * l * y) y ∧
      1 + l < 1 - l + 2 * l * y ∧ 0 < 1 + l) ∧
    StrictMonoOn (balance l) (Ici 0) ∧ balance l 0 = 0 ∧ Tendsto (balance l) atTop atTop ∧
    ∃ e, GlobalAttractor l m e ∧ ∀ y, 0 ≤ y → (drift l m y = 0 ↔ y = e) := by
  have mono := increasing hl small
  have zero : balance l 0 = 0 := by simp [balance]
  refine ⟨?_, ?_, mono, zero, ?_, ?_⟩
  · intro y hy
    have d := balanceDeriv (l := l) hy.2.ne
    rw [ite_eq_left hy.2] at d
    exact ⟨d, by linarith only [mul_pos hl (sub_pos.mpr hy.2)], sub_nonneg.mpr small⟩
  · intro y hy
    have h : 1 < y := hy
    have d := balanceDeriv (l := l) h.ne'
    rw [ite_eq_right h.not_gt] at d
    exact ⟨d, by linarith only [mul_pos hl (sub_pos.mpr h)], by positivity⟩
  · apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    exact balance_ge hl hy
  · have hc : Continuous (balance l) := by unfold balance; fun_prop
    obtain ⟨e, he, eq⟩ := intermediate_value_Icc hm hc.continuousOn
      (show m ∈ Icc (balance l 0) (balance l m) from ⟨zero.trans_le hm, balance_ge hl hm⟩)
    have uniq (y : ℝ) (hy : 0 ≤ y) : drift l m y = 0 ↔ y = e := by
      change m - balance l y = 0 ↔ _
      rw [sub_eq_zero]
      exact ⟨fun h => mono.injOn hy he.1 (h.symm.trans eq.symm), fun h => by rw [h, eq]⟩
    exact ⟨e, global_of_unique hl hm he.1 uniq, uniq⟩

private lemma belowOne {l m : ℝ} (big : 1 < l) (hm : 0 ≤ m) (lt : m < 1) :
    0 ≤ lowerRoot l m ∧ lowerRoot l m < 1 / l ∧ 0 < 1 - lowerRoot l m ∧
      GlobalAttractor l m (lowerRoot l m) ∧
      ∀ y, 0 ≤ y → (drift l m y = 0 ↔ y = lowerRoot l m) := by
  have hl : 0 < l := by linarith
  have hm' := lt.trans (stommel_fold_derivatives big).2.2.1
  obtain ⟨side, attr⟩ := lowerAttracts big hm hm'
  have uniq (y : ℝ) (_ : 0 ≤ y) : drift l m y = 0 ↔ y = lowerRoot l m := by
    rw [stommel_equilibria_iff hl hm]
    simp [lt.not_ge, lt.le, hm'.le]
  refine ⟨attr.1, ?_, sub_pos.mpr side, global_of_unique hl hm attr.1 uniq, uniq⟩
  rw [lowerRoot, div_lt_iff₀ (by positivity)]
  have hs : l - 1 < Real.sqrt ((1 + l) ^ 2 - 4 * l * m) := by
    rw [Real.lt_sqrt (by linarith)]
    nlinarith only [mul_pos hl (sub_pos.mpr lt)]
  rw [show 1 / l * (2 * l) = 2 by field_simp]
  linarith only [hs]

private lemma aboveFold {l m : ℝ} (big : 1 < l) (gt : foldForcing l < m) :
    1 < halineRoot l m ∧ 1 - halineRoot l m < 0 ∧ GlobalAttractor l m (halineRoot l m) ∧
      ∀ y, 0 ≤ y → (drift l m y = 0 ↔ y = halineRoot l m) := by
  have hl : 0 < l := by linarith
  have hm := (stommel_fold_derivatives big).2.2.1.trans gt
  have hm' : 0 ≤ m := by linarith
  obtain ⟨side, attr⟩ := highAttracts hl hm
  have uniq (y : ℝ) (_ : 0 ≤ y) : drift l m y = 0 ↔ y = halineRoot l m := by
    rw [stommel_equilibria_iff hl hm']
    simp [gt.not_ge, hm.le]
  exact ⟨side, sub_neg.mpr side, global_of_unique hl hm' attr.1 uniq, uniq⟩

private lemma hotBranches {l m : ℝ} (hl : 1 < l) (hm : 1 < m) (lt : m < foldForcing l) :
    let a := lowerRoot l m
    let b := upperRoot l m
    let c := halineRoot l m
    0 < a ∧ a < turningPoint l ∧ turningPoint l < b ∧ b < 1 ∧ 1 < c ∧
    (∀ y, 0 ≤ y → (drift l m y = 0 ↔ y = a ∨ y = b ∨ y = c)) ∧
    Attracting l m a ∧ ¬ Stable l m b ∧ Attracting l m c ∧
    0 < 1 - a ∧ 0 < 1 - b ∧ 1 - c < 0 ∧
    HasDerivAt (drift l m) (-Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) a ∧
    HasDerivAt (drift l m) (Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) b ∧
    HasDerivAt (drift l m) (-Real.sqrt ((l - 1) ^ 2 + 4 * l * m)) c ∧
    deriv (drift l m) a < 0 ∧ 0 < deriv (drift l m) b ∧ deriv (drift l m) c < 0 := by
  intro a b c
  have lpos : 0 < l := by linarith
  have mpos : 0 < m := by linarith
  obtain ⟨ha, ab, bc, hb, hc, da, db, dc⟩ := stommel_branch_derivatives hl hm lt
  have pos : 0 < Real.sqrt ((1 + l) ^ 2 - 4 * l * m) := by
    apply Real.sqrt_pos.mpr
    rw [foldForcing, lt_div_iff₀ (by positivity)] at lt
    linarith only [lt]
  have eqs (y : ℝ) : drift l m y = 0 ↔ y = a ∨ y = b ∨ y = c := by
    rw [stommel_equilibria_iff lpos mpos.le]
    simp [lt.le, hl, hl.le, hm.le, a, b, c]
  have neg : -Real.sqrt ((l - 1) ^ 2 + 4 * l * m) < 0 := neg_neg_of_pos (by positivity)
  have bb : 0 ≤ b := (ha.trans (ab.trans bc)).le
  exact ⟨ha, ab, bc, hb, hc, fun y _ => eqs y, (lowerAttracts hl mpos.le lt).2,
    unstable_of_deriv_pos lpos mpos.le bb ((eqs b).mpr (Or.inr (Or.inl rfl))) db pos,
    (highAttracts lpos hm).2, sub_pos.mpr (ab.trans (bc.trans hb)), sub_pos.mpr hb,
    sub_neg.mpr hc, da, db, dc, da.deriv.trans_lt (neg_neg_of_pos pos),
    pos.trans_eq db.deriv.symm, dc.deriv.trans_lt neg⟩

private lemma jumps {l : ℝ} (hl : 1 < l) :
    let u := fun m => if m ≤ foldForcing l then lowerRoot l m else halineRoot l m
    let v := fun m => if 1 < m then halineRoot l m else lowerRoot l m
    (∀ m ∈ Ico (0 : ℝ) (foldForcing l), Attracting l m (u m)) ∧
    (∀ m ∈ Ioi (foldForcing l), Attracting l m (u m)) ∧
    (∀ m ∈ Ici (0 : ℝ), Attracting l m (v m)) ∧
    (∀ m ∈ Ioo 1 (foldForcing l),
      u m = lowerRoot l m ∧ v m = halineRoot l m ∧ u m < 1 ∧ 1 < v m) ∧
    u (foldForcing l) = turningPoint l ∧ v 1 = 1 / l ∧
    Tendsto u (𝓝[<] (foldForcing l)) (𝓝 (turningPoint l)) ∧
    Tendsto u (𝓝[>] (foldForcing l)) (𝓝 (halineRoot l (foldForcing l))) ∧
    turningPoint l < 1 ∧ 1 < halineRoot l (foldForcing l) ∧
    Tendsto v (𝓝[>] (1 : ℝ)) (𝓝 1) ∧ Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 (1 / l)) ∧ 1 / l < 1 := by
  intro u v
  have h : 0 < l := by linarith
  obtain ⟨_, hi, hm, low, _, _, _, _, high⟩ := stommel_fold_derivatives hl
  obtain ⟨a, _, b, lt⟩ := corner hl
  have ca : Continuous (lowerRoot l) := by unfold lowerRoot; fun_prop
  have cb : Continuous (halineRoot l) := by unfold halineRoot; fun_prop
  refine ⟨?_, ?_, ?_, ?_, (ite_eq_left le_rfl).trans low, (ite_eq_right (lt_irrefl _)).trans a,
    ?_, ?_, hi, high, ?_, ?_, lt.trans hi⟩
  · intro m hm'
    unfold u
    rw [ite_eq_left hm'.2.le]
    exact (lowerAttracts hl hm'.1 hm'.2).2
  · intro m hm'
    have gt : foldForcing l < m := hm'
    unfold u
    rw [ite_eq_right gt.not_ge]
    exact (highAttracts h (hm.trans gt)).2
  · intro m hm'
    unfold v
    split
    · next e => exact (highAttracts h e).2
    · next e => exact (lowerAttracts hl hm' ((not_lt.mp e).trans_lt hm)).2
  · intro m hm'
    unfold u v
    rw [ite_eq_left hm'.2.le, ite_eq_left hm'.1]
    exact ⟨rfl, rfl, (lowerAttracts hl (zero_le_one.trans hm'.1.le) hm'.2).1,
      (highAttracts h hm'.1).1⟩
  · rw [← low]
    apply (ca.continuousWithinAt : ContinuousWithinAt _ (Iio _) _).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with m h'
    exact (ite_eq_left (le_of_lt h')).symm
  · apply (cb.continuousWithinAt : ContinuousWithinAt _ (Ioi _) _).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with m h'
    exact (ite_eq_right (not_le.mpr h')).symm
  · have lim : Tendsto (halineRoot l) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa only [b] using (cb.continuousWithinAt :
        ContinuousWithinAt (halineRoot l) (Ioi (1 : ℝ)) 1).tendsto
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with m h'
    exact (ite_eq_left (show 1 < m from h')).symm
  · rw [← a]
    apply (ca.continuousWithinAt :
      ContinuousWithinAt (lowerRoot l) (Iio (1 : ℝ)) 1).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with m h'
    exact (ite_eq_right (not_lt.mpr (le_of_lt h'))).symm

/-- Bistability, the upper saddle-node and quasistatic hysteresis for the reduced Stommel
equation `y' = μ - y * (1 + λ * |1 - y|)` on `y ≥ 0`, with `λ > 0` and `μ ≥ 0`.
The equation and transport convention `qStar y = 1 - y` are those of
`stommel_nondimensional_reduced_dynamics` and `stommel_exchange_sign`.
A forward solution is continuous on `[0, ∞)` and satisfies the equation
there using `HasDerivWithinAt`; existence and nonnegative forward invariance are conclusions.
Stability is Lyapunov stability relative to nonnegative initial states. Local asymptotic
stability adds convergence of all sufficiently close forward solutions; global asymptotic
stability adds convergence of every forward solution with nonnegative initial state.
Hysteresis means quasistatic selection of the stable frozen equilibria: the upward selection
uses the lower thermal branch through the upper fold and the haline branch above it, while
the downward selection uses the haline branch above forcing one and the thermal branch at
and below one. The four one-sided limits specify the jumps. At the upper fold the selected
thermal equilibrium is marginal, and at the lower threshold the haline limit is stagnation.

Sources: H. Stommel, *Thermohaline convection with two stable regimes of flow*,
Tellus 13(2) (1961), 224–230, https://doi.org/10.3402/tellusa.v13i2.9491;
G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed. (2017), §21.3,
https://doi.org/10.1017/9781107588417. -/
public theorem stommel_bistability_saddle_node_hysteresis
    (lambda mu : ℝ) (hlambda : 0 < lambda) (hmu : 0 ≤ mu) :
    let f := fun y : ℝ => y * (1 + lambda * |1 - y|)
    let g := fun m y : ℝ => m - f y
    let qStar := fun y : ℝ => 1 - y
    let yc := (1 + lambda) / (2 * lambda)
    let muC := (1 + lambda) ^ 2 / (4 * lambda)
    let y1 := fun m : ℝ =>
      (1 + lambda - Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * m)) / (2 * lambda)
    let y2 := fun m : ℝ =>
      (1 + lambda + Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * m)) / (2 * lambda)
    let y3 := fun m : ℝ =>
      (lambda - 1 + Real.sqrt ((lambda - 1) ^ 2 + 4 * lambda * m)) / (2 * lambda)
    let solution := fun (m : ℝ) (z : ℝ → ℝ) =>
      ContinuousOn z (Set.Ici 0) ∧
      ∀ t ∈ Set.Ici 0, HasDerivWithinAt z (g m (z t)) (Set.Ici 0) t
    let stable := fun m e : ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 → |z 0 - e| < δ →
          ∀ t ∈ Set.Ici 0, |z t - e| < ε
    let locallyAsymptoticallyStable := fun m e : ℝ =>
      0 ≤ e ∧ g m e = 0 ∧ stable m e ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℝ → ℝ,
        solution m z → 0 ≤ z 0 → |z 0 - e| < δ → Tendsto z atTop (nhds e)
    let globallyAsymptoticallyStable := fun m e : ℝ =>
      0 ≤ e ∧ g m e = 0 ∧ stable m e ∧
      ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 → Tendsto z atTop (nhds e)
    let upward := fun m : ℝ => if m ≤ muC then y1 m else y3 m
    let downward := fun m : ℝ => if 1 < m then y3 m else y1 m
    (∀ m : ℝ, 0 ≤ m → ∀ x : ℝ, 0 ≤ x →
      ∃ z : ℝ → ℝ, solution m z ∧ z 0 = x) ∧
    (∀ m : ℝ, 0 ≤ m → ∀ z : ℝ → ℝ, solution m z → 0 ≤ z 0 →
      ∀ t ∈ Set.Ici 0, 0 ≤ z t) ∧
    (∀ y : ℝ, (y < 1 ↔ 0 < qStar y) ∧ (1 < y ↔ qStar y < 0) ∧
      (y = 1 ↔ qStar y = 0)) ∧
    ((∃ a b : ℝ, a < 1 ∧ 1 < b ∧
      locallyAsymptoticallyStable mu a ∧ locallyAsymptoticallyStable mu b) ↔
      1 < lambda ∧ 1 < mu ∧ mu < muC) ∧
    (lambda ≤ 1 →
      (∀ y ∈ Set.Ico (0 : ℝ) 1,
        HasDerivAt f (1 + lambda - 2 * lambda * y) y ∧
        1 - lambda < 1 + lambda - 2 * lambda * y ∧ 0 ≤ 1 - lambda) ∧
      (∀ y ∈ Set.Ioi (1 : ℝ),
        HasDerivAt f (1 - lambda + 2 * lambda * y) y ∧
        1 + lambda < 1 - lambda + 2 * lambda * y ∧ 0 < 1 + lambda) ∧
      StrictMonoOn f (Set.Ici 0) ∧ f 0 = 0 ∧ Tendsto f atTop atTop ∧
      ∃ e : ℝ, globallyAsymptoticallyStable mu e ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = e)) ∧
    (1 < lambda →
      (1 / 2 < yc ∧ yc < 1 ∧ f yc = muC ∧ 1 < muC) ∧
      (mu < 1 →
        0 ≤ y1 mu ∧ y1 mu < 1 / lambda ∧ 0 < qStar (y1 mu) ∧
        globallyAsymptoticallyStable mu (y1 mu) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y1 mu)) ∧
      (mu = 1 →
        y1 mu = 1 / lambda ∧ 0 ≤ 1 / lambda ∧ 1 / lambda < yc ∧
        y2 mu = 1 ∧ y3 mu = 1 ∧ qStar 1 = 0 ∧
        locallyAsymptoticallyStable mu (1 / lambda) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = 1 / lambda ∨ y = 1)) ∧
      (1 < mu ∧ mu < muC →
        0 < y1 mu ∧ y1 mu < yc ∧ yc < y2 mu ∧ y2 mu < 1 ∧ 1 < y3 mu ∧
        (∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y1 mu ∨ y = y2 mu ∨ y = y3 mu)) ∧
        locallyAsymptoticallyStable mu (y1 mu) ∧
        ¬ stable mu (y2 mu) ∧ locallyAsymptoticallyStable mu (y3 mu) ∧
        0 < qStar (y1 mu) ∧ 0 < qStar (y2 mu) ∧ qStar (y3 mu) < 0 ∧
        HasDerivAt (g mu) (-(Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * mu))) (y1 mu) ∧
        HasDerivAt (g mu) (Real.sqrt ((1 + lambda) ^ 2 - 4 * lambda * mu)) (y2 mu) ∧
        HasDerivAt (g mu) (-(Real.sqrt ((lambda - 1) ^ 2 + 4 * lambda * mu))) (y3 mu) ∧
        deriv (g mu) (y1 mu) < 0 ∧ 0 < deriv (g mu) (y2 mu) ∧
        deriv (g mu) (y3 mu) < 0) ∧
      (mu = muC →
        y1 mu = yc ∧ y2 mu = yc ∧ g mu yc = 0 ∧
        HasDerivAt (g mu) 0 yc ∧ HasDerivAt (deriv (g mu)) (2 * lambda) yc ∧
        deriv (g mu) yc = 0 ∧ deriv (deriv (g mu)) yc = 2 * lambda ∧ 0 < 2 * lambda ∧
        1 < y3 mu ∧ locallyAsymptoticallyStable mu (y3 mu) ∧
        (∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = yc ∨ y = y3 mu))) ∧
      (muC < mu →
        1 < y3 mu ∧ qStar (y3 mu) < 0 ∧
        globallyAsymptoticallyStable mu (y3 mu) ∧
        ∀ y : ℝ, 0 ≤ y → (g mu y = 0 ↔ y = y3 mu)) ∧
      ((∀ m ∈ Set.Ico (0 : ℝ) muC, locallyAsymptoticallyStable m (upward m)) ∧
        (∀ m ∈ Set.Ioi muC, locallyAsymptoticallyStable m (upward m)) ∧
        (∀ m ∈ Set.Ici (0 : ℝ), locallyAsymptoticallyStable m (downward m)) ∧
        (∀ m ∈ Set.Ioo (1 : ℝ) muC,
          upward m = y1 m ∧ downward m = y3 m ∧ upward m < 1 ∧ 1 < downward m) ∧
        upward muC = yc ∧ downward 1 = 1 / lambda ∧
        Tendsto upward (nhdsWithin muC (Set.Iio muC)) (nhds yc) ∧
        Tendsto upward (nhdsWithin muC (Set.Ioi muC)) (nhds (y3 muC)) ∧
        yc < 1 ∧ 1 < y3 muC ∧
        Tendsto downward (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) ∧
        Tendsto downward (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / lambda)) ∧
        1 / lambda < 1)) := by
  intro f g qStar yc muC y1 y2 y3 solution stable localStable globalStable upward downward
  refine ⟨fun _ hm _ hx => exists_forward hlambda hm hx,
    fun _ hm _ hz hx => forward_nonneg hlambda hm hz hx, ?_,
    twoStable hlambda hmu, weakRegime hlambda hmu, ?_⟩
  · intro y
    unfold qStar
    exact ⟨sub_pos.symm, sub_neg.symm, eq_comm.trans sub_eq_zero.symm⟩
  intro big
  obtain ⟨lo, hi, threshold, low, up, zero, first, second, high⟩ :=
    stommel_fold_derivatives big
  have eq : balance lambda (turningPoint lambda) = foldForcing lambda :=
    (sub_eq_zero.mp zero).symm
  refine ⟨⟨lo, hi, eq, threshold⟩, belowOne big hmu, ?_, fun h => hotBranches big h.1 h.2,
    ?_, aboveFold big, jumps big⟩
  · intro one
    subst mu
    obtain ⟨a, b, c, lt⟩ := corner big
    have attr := (lowerAttracts big zero_le_one threshold).2
    rw [a] at attr
    refine ⟨a, by positivity, lt, b, c, sub_self _, attr, ?_⟩
    intro y _
    change drift lambda 1 y = 0 ↔ _
    rw [stommel_equilibria_iff hlambda zero_le_one, a, b, c]
    simp [threshold.le, big.le]
  · intro fold
    subst mu
    refine ⟨low, up, zero, first, second, first.deriv, second.deriv, by positivity, high,
      (highAttracts hlambda threshold).2, ?_⟩
    intro y _
    change drift lambda (foldForcing lambda) y = 0 ↔
      y = turningPoint lambda ∨ y = halineRoot lambda (foldForcing lambda)
    rw [stommel_equilibria_iff hlambda (zero_le_one.trans threshold.le), low, up]
    simp [big, big.le, threshold.le]

end EarthScience
