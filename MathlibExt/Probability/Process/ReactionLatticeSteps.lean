/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionPathJ1
public import MathlibExt.Probability.Process.ReactionTimeChangeUniqueness
import Mathlib.Tactic.Linarith

/-! # Local step structure of càdlàg paths on the integer lattice -/

@[expose] public section

open Filter Set Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

private lemma eq_of_lattice_dist_lt {d : ℕ} {v w : Fin d → ℝ}
    (hv : v ∈ range (integerVector d)) (hw : w ∈ range (integerVector d))
    (h : dist v w < 1) : v = w := by
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  exact congrArg _ (integerVector_eq_of_dist_lt_one h)

-- Close enough to a left limit, separation forces all values on its left to agree.
private lemma locally_const_left {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) (t : ℝ≥0) :
    ∃ δ > 0, ∀ a ∈ Metric.ball t δ ∩ Iio t, ∀ b ∈ Metric.ball t δ ∩ Iio t, x a = x b := by
  obtain ⟨l, hl⟩ := x.cadlag.tendsto_nhdsLT t
  have he := (Metric.tendsto_nhds.mp hl) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hr⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  refine ⟨δ, hδ, fun a ha b hb ↦ eq_of_lattice_dist_lt (hZ a) (hZ b) ?_⟩
  have ha' := hr ha.1 ha.2
  have hb' := hr hb.1 hb.2
  have ht := dist_triangle (x a) l (x b)
  rw [dist_comm l (x b)] at ht
  linarith only [ht, ha', hb']

private lemma locally_const_right {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) (t : ℝ≥0) :
    ∃ δ > 0, ∀ a ∈ Metric.ball t δ ∩ Ici t, x a = x t := by
  have hR := (isRightContinuous_iff_continuousWithinAt_Ici.mp x.cadlag.isRightContinuous) t
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hR 1 zero_lt_one
  exact ⟨δ, hδ, fun a ha ↦ eq_of_lattice_dist_lt (hZ a) (hZ t) (h ha.2 ha.1)⟩

/-- **Finitely many jumps of a lattice-valued càdlàg path on compact horizons.** Let
$X:[0,\infty)\to\mathbb R^d$ be càdlàg with every value in $\mathbb Z^d$. For any $T\geq 0$,
the set of times $t\in[0,T]$ at which $X$ is not continuous is finite.

Source: derived here using unit separation on each side of the path's one-sided limits. -/
theorem finite_discontinuities_on_Icc {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) (T : ℝ≥0) :
    {t ∈ Icc (0 : ℝ≥0) T | ¬ ContinuousAt x.toFun t}.Finite := by
  have h (t : ℝ≥0) : ∃ δ > 0, ∀ y ∈ Metric.ball t δ, y ≠ t → ContinuousAt x.toFun y := by
    obtain ⟨a, ha, hl⟩ := locally_const_left x hZ t
    obtain ⟨b, hb, hr⟩ := locally_const_right x hZ t
    refine ⟨min a b, lt_min ha hb, fun y hy hyne ↦ ?_⟩
    have hy' : dist y t < min a b := hy
    rcases lt_or_gt_of_ne hyne with hlt | hlt
    · have hyL : y ∈ Metric.ball t a ∩ Iio t := ⟨hy'.trans_le (min_le_left _ _), hlt⟩
      have hm := (Metric.isOpen_ball.inter isOpen_Iio).mem_nhds hyL
      apply (continuousAt_const (y := x y)).congr
      filter_upwards [hm] with z hz
      exact (hl z hz y hyL).symm
    · have hyR : y ∈ Metric.ball t b ∩ Ioi t := ⟨hy'.trans_le (min_le_right _ _), hlt⟩
      have hm := (Metric.isOpen_ball.inter isOpen_Ioi).mem_nhds hyR
      apply (continuousAt_const (y := x y)).congr
      filter_upwards [hm] with z hz
      exact (hr y ⟨hyR.1, hyR.2.le⟩).trans (hr z ⟨hz.1, hz.2.le⟩).symm
  choose δ hδ hlocal using h
  have hcover : Icc (0 : ℝ≥0) T ⊆ ⋃ t, Metric.ball t (δ t) := by
    intro t _
    exact mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hδ t)⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover (fun t ↦ Metric.ball t (δ t))
    (fun _ ↦ Metric.isOpen_ball) hcover
  refine S.finite_toSet.subset (fun y hy ↦ ?_)
  obtain ⟨t, htS⟩ := mem_iUnion.mp (hS hy.1)
  obtain ⟨ht, hyt⟩ := mem_iUnion.mp htS
  have he : y = t := by
    by_contra hne
    exact hy.2 (hlocal t y hyt hne)
  exact he.symm ▸ ht

/-- **A lattice path with no intervening discontinuity is constant.** For a lattice-valued
càdlàg path, if there are no discontinuities in $(s,t]$, the state at $t$ equals the state at
$s$. No left continuity at $s$ is required.

Source: derived here by connectedness of $[s,t]$ and the unit separation of the lattice. -/
theorem lattice_path_eq_of_no_discontinuity {d : ℕ} (x : ReactionPath d)
    (hZ : ∀ t, x t ∈ range (integerVector d)) {s t : ℝ≥0} (hst : s ≤ t)
    (hc : ∀ u ∈ Ioc s t, ContinuousAt x.toFun u) : x t = x s := by
  have hx : ContinuousOn x.toFun (Icc s t) := by
    intro u hu
    rcases hu.1.lt_or_eq with hlt | hEq
    · exact (hc u ⟨hlt, hu.2⟩).continuousWithinAt
    · subst u
      exact ((isRightContinuous_iff_continuousWithinAt_Ici.mp x.cadlag.isRightContinuous) s).mono
        (fun v hv ↦ hv.1)
  let A := Metric.ball (x s) (1 / 2)
  let B := {v | 1 / 2 < dist v (x s)}
  have hB : IsOpen B := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hAB : Disjoint A B := by
    refine disjoint_left.mpr fun v ha hb ↦ ?_
    change dist v (x s) < 1 / 2 at ha
    change 1 / 2 < dist v (x s) at hb
    exact hb.not_gt ha
  have hcover : x.toFun '' Icc s t ⊆ A ∪ B := by
    rintro _ ⟨u, _, rfl⟩
    by_cases h : x u = x s
    · exact Or.inl (h.symm ▸ Metric.mem_ball_self (by norm_num))
    · have hd : 1 ≤ dist (x u) (x s) := le_of_not_gt
        fun hd ↦ h (eq_of_lattice_dist_lt (hZ u) (hZ s) hd)
      exact Or.inr (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 1) hd)
  have hA : (x.toFun '' Icc s t ∩ A).Nonempty :=
    ⟨x s, ⟨s, ⟨le_rfl, hst⟩, rfl⟩, Metric.mem_ball_self (by norm_num)⟩
  have hin := (isPreconnected_Icc.image x.toFun hx).subset_left_of_subset_union
    Metric.isOpen_ball hB hAB hcover hA
  have ht : dist (x t) (x s) < 1 / 2 := hin ⟨t, ⟨hst, le_rfl⟩, rfl⟩
  exact eq_of_lattice_dist_lt (hZ t) (hZ s) (ht.trans (by norm_num))

end ProbabilityTheory.ReactionTimeChange
