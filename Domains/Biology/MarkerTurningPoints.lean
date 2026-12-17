/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Turning points of a marker under decaying radiation

The derivative of the marker, multiplied by the clearance integrating factor,
has derivative with the sign of the logarithmic growth rate of the input.
That rate is strictly increasing. Two applications of the mean value theorem
therefore force strict decrease between any two stationary times.

The ODEs are those of `marker_no_bounce_radiation_only`, with `rate` and
`markerInput` expanded. The argument uses only the equations and signs, not a
classification of the burden or an assumption on how the marker turns.
-/

namespace WantedExt.Biology.MarkerNoBounceRadiationWanted

open Set Filter Real
open scoped Topology

/-- Suppose `z` has derivative `d` at positive times. If a positive multiple `w * d`
has derivative `k * L` with `k` positive and `L` strictly increasing there, then `z`
strictly decreases between any two distinct positive zeros of `d`, endpoints included. -/
public theorem strictAntiOn_between_stationary (z d w k L : ℝ → ℝ)
    (dz : ∀ t, 0 < t → HasDerivAt z (d t) t)
    (dg : ∀ t, 0 < t → HasDerivAt (fun r => w r * d r) (k t * L t) t)
    (hw : ∀ t, 0 < t → 0 < w t) (hk : ∀ t, 0 < t → 0 < k t)
    (hL : StrictMonoOn L (Ioi 0)) {a b : ℝ} (ha : 0 < a)
    (da : d a = 0) (db : d b = 0) : StrictAntiOn z (Icc a b) := by
  let g := fun t => w t * d t
  have mvt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
      ∃ t ∈ Ioo x y, k t * L t = (g y - g x) / (y - x) :=
    exists_hasDerivAt_eq_slope g (fun t => k t * L t) hxy
      (fun t ht => (dg t (hx.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => dg t (hx.trans ht.1))
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun t ht => (dz t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
  rw [interior_Icc]
  intro t ht
  have ht0 := ha.trans ht.1
  rw [(dz t ht0).deriv]
  by_contra! h
  have gt : 0 ≤ g t := mul_nonneg (hw t ht0).le h
  obtain ⟨i, hi, ei⟩ := mvt ha ht.1
  obtain ⟨j, hj, ej⟩ := mvt ht0 ht.2
  have ga : g a = 0 := by simp [g, da]
  have gb : g b = 0 := by simp [g, db]
  have hi0 := ha.trans hi.1
  have hj0 := ht0.trans hj.1
  have li : 0 ≤ L i := by
    apply (mul_nonneg_iff_of_pos_left (hk i hi0)).mp
    rw [ei, ga, sub_zero]
    exact div_nonneg gt (sub_nonneg.mpr ht.1.le)
  have lj := li.trans_lt (hL hi0 hj0 (hi.2.trans hj.1))
  have pos := mul_pos (hk j hj0) lj
  rw [ej, gb] at pos
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr gt)
    (sub_nonneg.mpr ht.2.le))) pos

private theorem burdenPos {p₁ s₁ l : ℝ} (hl : 0 < l) {x : ℝ → ℝ} (hx : 0 < x 0)
    (dx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((p₁ - s₁ * exp (-l * t)) * x t) (Ici 0) t)
    (t : ℝ) (ht : 0 < t) : 0 < x t := by
  let A := fun r => -(p₁ * r) - s₁ / l * exp (-l * r)
  let f := fun r => exp (A r) * x r
  have dc (r : ℝ) (hr : 0 < r) : HasDerivAt f 0 r := by
    have e := (((hasDerivAt_id' r).const_mul (-l)).exp.const_mul (s₁ / l))
    have d := (((hasDerivAt_id' r).const_mul p₁).neg.sub e).exp.mul
      ((dx r hr.le).hasDerivAt (Ici_mem_nhds hr))
    convert d using 1
    field_simp
    ring
  have continuous : ContinuousOn f (Icc 0 t) := by
    have ac : Continuous A := by unfold A; fun_prop
    exact (Real.continuous_exp.comp ac).continuousOn.mul (fun r hr =>
      (dx r hr.1).continuousWithinAt.mono Icc_subset_Ici_self)
  obtain ⟨r, _, eq⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht continuous
    (fun r hr => dc r hr.1)
  have same : f t = f 0 := sub_eq_zero.mp (by
    simpa using (div_eq_iff (sub_pos.mpr ht).ne').mp eq.symm)
  have pos : 0 < f t := same.symm ▸ (show 0 < f 0 from mul_pos (exp_pos _) hx)
  exact pos_of_mul_pos_right pos (exp_pos (A t)).le

/-- In the radiation-only model, positive-time local maxima of the marker precede
its positive-time local minima: a common cut in `[0, ∞]` separates them, and no
local minimum is followed by a local maximum. Even non-strict extrema are covered.
The initial burden is positive, radiation strength `s₁` and decay `l` are positive,
and `p,s` are nonnegative with positive sum. Baseline growth `p₁`, clearance `u`
and the initial marker value are unrestricted. Both ODEs hold on the half-line,
with one-sided derivatives at zero. -/
public theorem no_bounce_of_radiation (p₁ s₁ l p s u : ℝ) (hs₁ : 0 < s₁) (hl : 0 < l)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hps : 0 < p + s) (x z : ℝ → ℝ) (hx : 0 < x 0)
    (dx : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x ((p₁ - s₁ * exp (-l * t)) * x t) (Ici 0) t)
    (dz : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((p + s * exp (-l * t)) * x t - u * z t) (Ici 0) t) :
    (∃ τ : WithTop ℝ, 0 ≤ τ ∧
      (∀ a : ℝ, 0 < a → IsLocalMax z a → (a : WithTop ℝ) ≤ τ) ∧
      (∀ b : ℝ, 0 < b → IsLocalMin z b → τ ≤ (b : WithTop ℝ))) ∧
    (∀ b a : ℝ, 0 < b → b < a → IsLocalMin z b → IsLocalMax z a → False) := by
  let r := fun t => exp (-l * t)
  let q := fun t => p + s * r t
  let d := fun t => q t * x t - u * z t
  let w := fun t => exp (u * t)
  let k := fun t => w t * q t * x t
  let L := fun t => p₁ - s₁ * r t - l * (s * r t / q t)
  have qp (t : ℝ) : 0 < q t := by
    rcases hs.eq_or_lt with eq | pos
    · simpa [q, ← eq] using hps
    · exact add_pos_of_nonneg_of_pos hp (mul_pos pos (exp_pos _))
  have incr : StrictMonoOn L (Ioi 0) := by
    intro a _ b _ hab
    have h : r b < r a := exp_lt_exp.mpr (mul_lt_mul_of_neg_left hab (neg_lt_zero.mpr hl))
    have e : s * r b / q b ≤ s * r a / q a := by
      rw [div_le_div_iff₀ (qp b) (qp a)]
      unfold q
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le hs) hp]
    unfold L
    linarith [mul_le_mul_of_nonneg_left e hl.le, mul_lt_mul_of_pos_left h hs₁]
  have zd (t : ℝ) (ht : 0 < t) : HasDerivAt z (d t) t :=
    (dz t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have wd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun y => w y * d y) (k t * L t) t := by
    have qt := (((hasDerivAt_id' t).const_mul (-l)).exp.const_mul s).const_add p
    have xt := (dx t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have eq := ((hasDerivAt_id' t).const_mul u).exp.mul
      ((qt.mul xt).sub ((zd t ht).const_mul u))
    convert eq using 1
    have nq := (qp t).ne'
    unfold k L d w
    change exp (u * t) * q t * x t * (p₁ - s₁ * r t - l * (s * r t / q t)) =
      exp (u * t) * (u * 1) * (q t * x t - u * z t) + exp (u * t) *
        (s * (r t * (-l * 1)) * x t + q t * ((p₁ - s₁ * r t) * x t) -
          u * (q t * x t - u * z t))
    field_simp
    ring
  have noBounce (b a : ℝ) (hb : 0 < b) (hba : b < a) (mn : IsLocalMin z b)
      (mx : IsLocalMax z a) : False := by
    have fall := strictAntiOn_between_stationary z d w k L zd wd (fun _ _ => exp_pos _)
      (fun t ht => mul_pos (mul_pos (exp_pos _) (qp t)) (burdenPos hl hx dx t ht))
      incr hb (mn.hasDerivAt_eq_zero (zd b hb))
      (mx.hasDerivAt_eq_zero (zd a (hb.trans hba)))
    have right : ∀ᶠ t in 𝓝[>] b, z b ≤ z t :=
      (show ∀ᶠ t in 𝓝 b, z b ≤ z t from mn).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, le, ht⟩ := (right.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT hba))).exists
    exact (fall (left_mem_Icc.mpr hba.le) ⟨ht.1.le, ht.2⟩ ht.1).not_ge le
  refine ⟨?_, noBounce⟩
  let M := {a : ℝ | a = 0 ∨ 0 < a ∧ IsLocalMax z a}
  have zero : (0 : ℝ) ∈ M := Or.inl rfl
  have bound (b : ℝ) (hb : 0 < b) (mn : IsLocalMin z b) (a : ℝ) (ha : a ∈ M) : a ≤ b := by
    rcases ha with rfl | ⟨_, mx⟩
    · exact hb.le
    · exact le_of_not_gt fun lt => noBounce b a hb lt mn mx
  by_cases existsMin : ∃ b, 0 < b ∧ IsLocalMin z b
  · obtain ⟨b, hb, mn⟩ := existsMin
    have bd : BddAbove M := ⟨b, fun a ha => bound b hb mn a ha⟩
    refine ⟨↑(sSup M), ?_, fun a ha mx => WithTop.coe_le_coe.mpr
      (le_csSup bd (show a ∈ M from Or.inr ⟨ha, mx⟩)), ?_⟩
    · exact WithTop.coe_le_coe.mpr (le_csSup bd zero)
    · exact fun c hc m => WithTop.coe_le_coe.mpr (csSup_le ⟨0, zero⟩ (bound c hc m))
  · exact ⟨⊤, le_top, fun _ _ _ => le_top, fun b hb m => (existsMin ⟨b, hb, m⟩).elim⟩

end WantedExt.Biology.MarkerNoBounceRadiationWanted
