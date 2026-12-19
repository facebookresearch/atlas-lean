/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StommelEquilibria
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward dynamics of the reduced Stommel equation

## i. Overview

Clip the state outside a bounded interval to solve on arbitrary finite time intervals.
Uniqueness makes the finite solutions agree. Strict barriers then remove the clipping.

## ii. Key results

The nonnegative half-line is forward invariant. An inward drift makes a steady state
attracting, while a strictly outward drift on its right precludes stability.

## iii. References

The vector field is that of `EarthScience.stommel_nondimensional_reduced_dynamics`.
The arguments below use the scalar equation directly.
-/

@[expose] public section

namespace EarthScience.Stommel

open Set Filter Topology Metric
open scoped NNReal

/-- A trajectory on the nonnegative time axis, with the right derivative at time zero. -/
def Forward (l m : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Ici 0) ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (drift l m (z t)) (Ici 0) t

/-- Lyapunov stability relative to nonnegative initial states. -/
def Stable (l m e : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z, Forward l m z → 0 ≤ z 0 → |z 0 - e| < δ →
    ∀ t ∈ Ici (0 : ℝ), |z t - e| < ε

/-- Local asymptotic stability for the forward equation on nonnegative states. -/
def Attracting (l m e : ℝ) : Prop :=
  0 ≤ e ∧ drift l m e = 0 ∧ Stable l m e ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, Forward l m z → 0 ≤ z 0 → |z 0 - e| < δ → Tendsto z atTop (𝓝 e)

/-- Global asymptotic stability for the forward equation on nonnegative states. -/
def GlobalAttractor (l m e : ℝ) : Prop :=
  0 ≤ e ∧ drift l m e = 0 ∧ Stable l m e ∧
    ∀ z, Forward l m z → 0 ≤ z 0 → Tendsto z atTop (𝓝 e)

variable {l m x e : ℝ} {z : ℝ → ℝ}

private lemma ceiling {v f : ℝ → ℝ} {s a t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt v (f u) (Ici 0) u)
    (h₀ : v s ≤ a) (h : ∀ u, 0 ≤ u → v u = a → f u < 0) : v t ≤ a := by
  have hc : ContinuousOn v (Ici 0) := fun u hu => (hd u hu).continuousWithinAt
  exact image_le_of_deriv_right_lt_deriv_boundary (f' := f) (B := fun _ => a) (B' := fun _ => 0)
    (hc.mono (fun _ hu => hs.trans hu.1))
    (fun u hu => (hd u (hs.trans hu.1)).mono (Ici_subset_Ici.mpr (hs.trans hu.1)))
    h₀ (fun u => hasDerivAt_const u a) (fun u hu => h u (hs.trans hu.1)) ⟨ht, le_rfl⟩

private lemma positiveBelow (hl : 0 < l) (hm : 0 ≤ m) (hx : x < 0) : 0 < drift l m x := by
  have h := mul_neg_of_neg_of_pos hx (by positivity : 0 < 1 + l * |1 - x|)
  exact sub_pos.mpr (h.trans_le hm)

private lemma negativeAbove (hl : 0 < l) (hm : 0 ≤ m) (hx : m < x) : drift l m x < 0 := by
  have h := mul_nonneg (hm.trans hx.le) (mul_nonneg hl.le (abs_nonneg (1 - x)))
  unfold drift
  linarith only [hx, h]

private lemma nonnegOfBelow {f : ℝ → ℝ}
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (f (z t)) (Ici 0) t)
    (hx : 0 ≤ z 0) (h : ∀ y, y < 0 → 0 < f y) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ z t := by
  by_contra! neg
  let a := -(z t) / 2
  have ha : 0 < a := by unfold a; linarith
  have h' := ceiling (v := -z) (f := fun u => -f (z u)) (a := a) le_rfl ht
    (fun u hu => (hd u hu).neg) (by change -z 0 ≤ a; linarith)
    (fun u _ he => neg_lt_zero.mpr (h _ (by change -z u = a at he; linarith)))
  change -z t ≤ -(z t) / 2 at h'
  linarith

/-- Nonnegative initial salinity contrast stays nonnegative for positive parameter
and nonnegative forcing. -/
theorem forward_nonneg (hl : 0 < l) (hm : 0 ≤ m) (hz : Forward l m z) (hx : 0 ≤ z 0)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ z t :=
  nonnegOfBelow hz.2 hx (fun _ h => positiveBelow hl hm h) t ht

private lemma boundedFlow {f : ℝ → ℝ} {K B : ℝ≥0} (lip : LipschitzWith K f)
    (bound : ∀ y, ‖f y‖ ≤ B) (x : ℝ) :
    ∃ z : ℝ → ℝ, z 0 = x ∧ ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (f (z t)) (Ici 0) t := by
  have finite (T : ℝ) : ∃ u : ℝ → ℝ, u 0 = x ∧
      ∀ t ∈ Icc 0 (max T 0 + 1), HasDerivWithinAt u (f (u t)) (Icc 0 (max T 0 + 1)) t := by
    let b := max T 0 + 1
    have hb : 0 ≤ b := by unfold b; positivity
    let a : ℝ≥0 := ⟨B * b, mul_nonneg B.coe_nonneg hb⟩
    let t₀ : Icc (0 : ℝ) b := ⟨0, le_rfl, hb⟩
    have h : IsPicardLindelof (fun _ => f) t₀ x a 0 B K := by
      refine ⟨fun _ _ => lip.lipschitzOnWith, fun _ _ => continuousOn_const,
        fun _ _ y _ => bound y, ?_⟩
      change (B : ℝ) * max (b - 0) (0 - 0) ≤ (B : ℝ) * b - (↑(0 : ℝ≥0) : ℝ)
      simp [max_eq_left hb]
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose u hu hd using finite
  have same (a b t : ℝ) (ht : 0 ≤ t) (ha : t ≤ max a 0 + 1) (hb : t ≤ max b 0 + 1) :
      u a t = u b t := by
    have con (r : ℝ) (hr : t ≤ max r 0 + 1) : ContinuousOn (u r) (Icc 0 t) :=
      fun s hs => ((hd r s ⟨hs.1, hs.2.trans hr⟩).mono (Icc_subset_Icc_right hr)).continuousWithinAt
    have diff (r : ℝ) (hr : t ≤ max r 0 + 1) (s : ℝ) (hs : s ∈ Ico 0 t) :
        HasDerivWithinAt (u r) (f (u r s)) (Ici s) s :=
      (hd r s ⟨hs.1, hs.2.le.trans hr⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le hr⟩)
    exact ODE_solution_unique (v := fun _ => f) (fun _ => lip) (con a ha) (diff a ha)
      (con b hb) (diff b hb) ((hu a).trans (hu b).symm) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
  refine ⟨fun t => u t t, hu 0, fun t ht => ?_⟩
  have h : t < max t 0 + 1 := by linarith [le_max_left t 0]
  have nh : Icc 0 (max t 0 + 1) ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds h)
  apply ((hd t t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin nh).congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [nh] with s hs
  exact same s t s hs.1 (by linarith [le_max_left s 0]) hs.2

private lemma clippedLip (hl : 0 < l) {B : ℝ} (hB : 1 ≤ B) (m : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y => drift l m (min (max y (-1)) B)) := by
  let p := fun y : ℝ => min (max y (-1)) B
  have hp : LipschitzWith 1 p := (LipschitzWith.id.max_const (-1)).min_const B
  have bp (y : ℝ) : |p y| ≤ B := abs_le.mpr
    ⟨le_min (by linarith [le_max_right y (-1)]) (by linarith), min_le_right _ _⟩
  have hB' : 0 < B := by linarith
  let K : ℝ≥0 := ⟨1 + l * (1 + B) + B * l, by positivity⟩
  refine ⟨K, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  have sub : |p x - p y| ≤ |x - y| := by simpa [Real.dist_eq] using hp.dist_le_mul x y
  have dist : abs (|1 - p x| - |1 - p y|) ≤ |x - y| := by
    apply le_trans (abs_abs_sub_abs_le_abs_sub _ _)
    rw [show 1 - p x - (1 - p y) = p y - p x by ring, abs_sub_comm]
    exact sub
  have small : |1 - p x| ≤ 1 + B := by
    have h := abs_le.mp (bp x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, Real.dist_eq]
  change |drift l m (p x) - drift l m (p y)| ≤ (1 + l * (1 + B) + B * l) * |x - y|
  have e : drift l m (p x) - drift l m (p y) =
      (p y - p x) * (1 + l * |1 - p x|) + p y * l * (|1 - p y| - |1 - p x|) := by
    unfold drift
    ring
  rw [e, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + l * |1 - p x|), abs_sub_comm, mul_comm]
    exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left small hl.le) 1) sub
      (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_mul, abs_of_pos hl, abs_sub_comm]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (bp y) hl.le) dist (abs_nonneg _) (by positivity)

/-- Every nonnegative initial contrast has a forward solution on the entire half-line
when the parameter is positive and the forcing is nonnegative. -/
theorem exists_forward (hl : 0 < l) (hm : 0 ≤ m) (hx : 0 ≤ x) :
    ∃ z : ℝ → ℝ, Forward l m z ∧ z 0 = x := by
  let B := m + x + 1
  have hB : 1 ≤ B := by unfold B; linarith
  let p := fun y : ℝ => min (max y (-1)) B
  let f := fun y => drift l m (p y)
  obtain ⟨K, lip⟩ := clippedLip hl hB m
  have cont : Continuous (drift l m) := by unfold drift; fun_prop
  obtain ⟨L, bound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cont.continuousOn (s := Icc (-1) B))
  have hf (y : ℝ) : ‖f y‖ ≤ (⟨max L 0, le_max_right _ _⟩ : ℝ≥0) := by
    have b : p y ∈ Icc (-1) B :=
      ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
    exact (bound (p y) b).trans (le_max_left _ _)
  obtain ⟨u, hu, hd⟩ := boundedFlow lip hf x
  have hn := nonnegOfBelow (f := f) hd (hu.symm ▸ hx) (fun y hy =>
    positiveBelow hl hm (lt_of_le_of_lt (min_le_left _ _) (max_lt hy (by norm_num))))
  have htop (t : ℝ) (ht : 0 ≤ t) : u t ≤ B := by
    apply ceiling (f := fun s => f (u s)) le_rfl ht hd (by rw [hu]; unfold B; linarith)
    intro s _ eq
    have ep : p (u s) = B := by rw [eq]; exact min_eq_right (le_max_left _ _)
    unfold f
    rw [ep]
    exact negativeAbove hl hm (by unfold B; linarith)
  refine ⟨u, ⟨fun t ht => (hd t ht).continuousWithinAt, fun t ht => ?_⟩, hu⟩
  have ep : p (u t) = u t := by
    unfold p
    rw [max_eq_left (by linarith [hn t ht] : -1 ≤ u t), min_eq_left (htop t ht)]
  exact (hd t ht).congr_deriv (congrArg (drift l m) ep)

private lemma driftCont (l m : ℝ) : Continuous (drift l m) := by unfold drift; fun_prop

-- A continuously differentiable scalar observable with a uniformly negative
-- derivative cannot stay nonnegative on the entire forward ray.
private lemma descent {v f : ℝ → ℝ} {a : ℝ} (ha : a < 0)
    (hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (f t) (Ici 0) t)
    (hv : ∀ t, 0 ≤ t → 0 ≤ v t) (hf : ∀ t, 0 ≤ t → f t ≤ a) : False := by
  let T := (v 0 + 1) / (-a)
  have hT : 0 < T := div_pos (by linarith [hv 0 le_rfl]) (neg_pos.mpr ha)
  have ht : T * (-a) = v 0 + 1 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope v f hT
    (fun t h => ((hd t h.1).mono Icc_subset_Ici_self).continuousWithinAt)
    (fun t h => (hd t h.1.le).hasDerivAt (Ici_mem_nhds h.1))
  rw [sub_zero] at e
  have h := (div_le_iff₀ hT).mp (e.symm.trans_le (hf u hu.1.le))
  linarith only [h, ht, hv T hT.le]

private def Inward (l m e r : ℝ) : Prop :=
  ∀ y, y ≠ e → |y - e| ≤ r → 2 * (y - e) * drift l m y < 0

private lemma energy (hz : Forward l m z) (e : ℝ) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s => (z s - e) ^ 2) (2 * (z t - e) * drift l m (z t)) (Ici 0) t := by
  have h := ((hz.2 t ht).sub_const e).pow 2
  exact h.congr_deriv (by norm_num)

private lemma trap {r s t a : ℝ} (h : Inward l m e r) (hz : Forward l m z)
    (hs : 0 ≤ s) (ht : s ≤ t) (ha : 0 < a) (har : a ≤ r) (h₀ : |z s - e| ≤ a) :
    |z t - e| ≤ a := by
  have hstart : (z s - e) ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have hb := ceiling hs ht (energy hz e) hstart (by
    intro u _ hu
    have eq : |z u - e| = a := (sq_eq_sq₀ (abs_nonneg _) ha.le).mp (by rw [sq_abs, hu])
    apply h _ _ (eq.le.trans har)
    intro he
    rw [he, sub_self, abs_zero] at eq
    exact ha.ne eq)
  simpa only [abs_of_pos ha] using sq_le_sq.mp hb

private lemma converges {r : ℝ} (h : Inward l m e r) (hz : Forward l m z)
    (hr : 0 < r) (h₀ : |z 0 - e| ≤ r) : Tendsto z atTop (𝓝 e) := by
  have stays (t : ℝ) (ht : 0 ≤ t) := trap h hz le_rfl ht hr le_rfl h₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let a := min r (ε / 2)
  have ha : 0 < a := lt_min hr (by linarith)
  have small : a < ε := (min_le_right _ _).trans_lt (by linarith)
  suffices reach : ∃ s : ℝ, 0 ≤ s ∧ |z s - e| ≤ a by
    obtain ⟨s, hs, he⟩ := reach
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [Real.dist_eq]
    exact (trap h hz hs ht ha (min_le_left _ _) he).trans_lt small
  by_contra! never
  let S := Icc (e - r) (e + r) ∩ {y | a ≤ |y - e|}
  let F := fun y => 2 * (y - e) * drift l m y
  have mem (t : ℝ) (ht : 0 ≤ t) : z t ∈ S := by
    have b := abs_le.mp (stays t ht)
    exact ⟨⟨by linarith, by linarith⟩, (never t ht).le⟩
  have compact : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have cont : Continuous F := (continuous_const.mul (continuous_id.sub continuous_const)).mul
    (driftCont l m)
  obtain ⟨y, hy, top⟩ := compact.exists_isMaxOn ⟨_, mem 0 le_rfl⟩ cont.continuousOn
  have ne : y ≠ e := by
    intro eq
    have hle : a ≤ |y - e| := hy.2
    rw [eq, sub_self, abs_zero] at hle
    exact ha.not_ge hle
  have neg : F y < 0 := h y ne (abs_le.mpr
    ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
  exact descent neg (energy hz e) (fun _ _ => sq_nonneg _) (fun t ht => top (mem t ht))

private lemma stableIn {r : ℝ} (hr : 0 < r) (h : Inward l m e r) : Stable l m e := by
  intro ε hε
  let a := min r (ε / 2)
  have ha : 0 < a := lt_min hr (by linarith)
  refine ⟨a, ha, fun _ hz _ h₀ t ht => ?_⟩
  exact (trap h hz le_rfl ht ha (min_le_left _ _) h₀.le).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))

/-- A nonnegative equilibrium with strictly negative drift derivative is locally
asymptotically stable, with initial conditions restricted to nonnegative states. -/
theorem attracting_of_deriv_neg {d : ℝ} (he : 0 ≤ e) (h : drift l m e = 0)
    (hd : HasDerivAt (drift l m) d e) (neg : d < 0) : Attracting l m e := by
  have lim : ∀ᶠ y in 𝓝[≠] e, slope (drift l m) e y < 0 :=
    hd.tendsto_slope.eventually (gt_mem_nhds neg)
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp lim)
  have h' : Inward l m e (r / 2) := by
    intro y ne close
    have hn := good (y := y) (by rw [Real.dist_eq]; linarith) ne
    rw [slope_def_field, h, sub_zero] at hn
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    have prod := mul_neg_of_neg_of_pos hn pos
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] at prod
    linarith only [prod]
  exact ⟨he, h, stableIn (by linarith) h', r / 2, by linarith,
    fun _ hz _ hx => converges h' hz (by linarith) hx.le⟩

/-- A unique nonnegative equilibrium attracts all nonnegative initial states and
is Lyapunov stable for positive parameter and nonnegative forcing. -/
theorem global_of_unique (hl : 0 < l) (hm : 0 ≤ m) (he : 0 ≤ e)
    (uniq : ∀ y, 0 ≤ y → (drift l m y = 0 ↔ y = e)) : GlobalAttractor l m e := by
  have only (y : ℝ) (h : drift l m y = 0) : y = e := by
    rcases le_or_gt 0 y with hy | hy
    · exact (uniq y hy).mp h
    · exact ((positiveBelow hl hm hy).ne h.symm).elim
  have inward (r : ℝ) : Inward l m e r := by
    intro y ne _
    rcases lt_or_gt_of_ne ne with lt | gt
    · apply mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr lt))
      by_contra! hy
      let a := min y 0 - 1
      have ay : a ≤ y := by unfold a; linarith [min_le_left y 0]
      have ha : a < 0 := by unfold a; linarith [min_le_right y 0]
      obtain ⟨b, hb, ez⟩ := intermediate_value_Icc' ay (driftCont l m).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨hy, (positiveBelow hl hm ha).le⟩)
      exact lt.ne ((only b ez).symm.trans_le hb.2 |>.antisymm lt.le |>.symm)
    · apply mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr gt))
      by_contra! hy
      let a := max y m + 1
      have ya : y ≤ a := by unfold a; linarith [le_max_left y m]
      have ha : m < a := by unfold a; linarith [le_max_right y m]
      obtain ⟨b, hb, ez⟩ := intermediate_value_Icc' ya (driftCont l m).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨(negativeAbove hl hm ha).le, hy⟩)
      exact gt.not_ge (hb.1.trans_eq (only b ez))
  refine ⟨he, (uniq e he).2 rfl, stableIn zero_lt_one (inward 1), fun z hz _ => ?_⟩
  exact converges (inward (|z 0 - e| + 1)) hz (by positivity) (by linarith)

/-- If the drift points strictly to the right immediately above a nonnegative
state, it is not Lyapunov stable. -/
theorem unstable_of_right (hl : 0 < l) (hm : 0 ≤ m) (he : 0 ≤ e) {r : ℝ} (hr : 0 < r)
    (out : ∀ y, e < y → y ≤ e + r → 0 < drift l m y) : ¬ Stable l m e := by
  intro stable
  obtain ⟨δ, hδ, hs⟩ := stable r hr
  let a := e + min δ r / 2
  have ea : e < a := by unfold a; linarith [lt_min hδ hr]
  have ar : a ≤ e + r := by unfold a; linarith [min_le_right δ r]
  obtain ⟨u, hu, init⟩ := exists_forward hl hm (he.trans ea.le)
  have near : |u 0 - e| < δ := by
    rw [init, abs_of_pos (sub_pos.mpr ea)]
    unfold a
    linarith [min_le_left δ r]
  have mem (t : ℝ) (ht : 0 ≤ t) : u t ∈ Icc a (e + r) := by
    have low := ceiling (v := -u) (f := fun s => -drift l m (u s)) (a := -a) le_rfl ht
      (fun s h => (hu.2 s h).neg) (by simp [init]) (by
        intro s _ eq
        change -u s = -a at eq
        rw [neg_inj.mp eq]
        exact neg_lt_zero.mpr (out a ea ar))
    have h₀ := (he.trans ea.le).trans_eq init.symm
    exact ⟨neg_le_neg_iff.mp low, by linarith [(abs_lt.mp (hs u hu h₀ near t ht)).2]⟩
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, mem 0 le_rfl⟩
    (driftCont l m).continuousOn
  have neg := neg_lt_zero.mpr (out y (ea.trans_le hy.1) hy.2)
  apply descent (v := fun t => e + r - u t) (f := fun t => -drift l m (u t)) neg
  · exact fun t ht => (hu.2 t ht).const_sub _
  · exact fun t ht => sub_nonneg.mpr (mem t ht).2
  · exact fun t ht => neg_le_neg (hmin (mem t ht))

/-- A nonnegative equilibrium with positive drift derivative is unstable for
positive parameter and nonnegative forcing. -/
theorem unstable_of_deriv_pos (hl : 0 < l) (hm : 0 ≤ m) (he : 0 ≤ e) (h : drift l m e = 0)
    {d : ℝ} (hd : HasDerivAt (drift l m) d e) (pos : 0 < d) : ¬ Stable l m e := by
  have lim : ∀ᶠ y in 𝓝[≠] e, 0 < slope (drift l m) e y :=
    hd.tendsto_slope.eventually (lt_mem_nhds pos)
  obtain ⟨r, hr, good⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp lim)
  apply unstable_of_right hl hm he (show 0 < r / 2 by linarith)
  intro y hy hye
  have hn := good (y := y) (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy)]; linarith) hy.ne'
  rw [slope_def_field, h, sub_zero] at hn
  simpa only [zero_mul] using (lt_div_iff₀ (sub_pos.mpr hy)).mp hn

end EarthScience.Stommel
