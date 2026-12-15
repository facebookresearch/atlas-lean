/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ReactionPathJ1
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Linarith

/-! # Evaluation measurability for the sequential J1 path model -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped NNReal Topology

namespace ProbabilityTheory.ReactionTimeChange

open WantedExt.Biology.LocalCommonReactionPathWanted

-- In each open interval there are continuity times, by the small-oscillation form of Baire.
private lemma dense_continuity_times {E : Type*} [PseudoMetricSpace E]
    {f : ℝ≥0 → E} (hR : IsRightContinuous f) : Dense {t | ContinuousAt f t} := by
  let V (n : ℕ) : Set (Set ℝ≥0) := {U | IsOpen U ∧ ∀ x ∈ U, ∀ y ∈ U,
    dist (f x) (f y) < 1 / ((n : ℝ) + 1)}
  let W (n : ℕ) : Set ℝ≥0 := ⋃₀ V n
  have hopen (n : ℕ) : IsOpen (W n) := isOpen_sUnion (fun _ h ↦ h.1)
  have hd (n : ℕ) : Dense (W n) := by
    rw [dense_iff_inter_open]
    intro U hU hUn
    obtain ⟨a, ha⟩ := hUn
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU a ha
    have he : 0 < (1 / ((n : ℝ) + 1)) / 2 := by positivity
    obtain ⟨ρ, hρ, hr⟩ := Metric.continuousWithinAt_iff.mp (hR a) _ he
    let q := (min δ ρ).toNNReal
    have hpos : 0 < q := Real.toNNReal_pos.mpr (lt_min hδ hρ)
    have hq : (q : ℝ) = min δ ρ := Real.coe_toNNReal _ (le_min hδ.le hρ.le)
    have hclose (x : ℝ≥0) (hx : x ∈ Ioo a (a + q)) : dist x a < min δ ρ := by
      have hlt := NNReal.coe_lt_coe.mpr hx.2
      rw [NNReal.coe_add, hq] at hlt
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx.1.le))]
      linarith only [hlt]
    have hv : Ioo a (a + q) ∈ V n := by
      refine ⟨isOpen_Ioo, fun x hx y hy ↦ ?_⟩
      have hx' := hr hx.1 ((hclose x hx).trans_le (min_le_right _ _))
      have hy' := hr hy.1 ((hclose y hy).trans_le (min_le_right _ _))
      have ht := dist_triangle (f x) (f a) (f y)
      rw [dist_comm (f a) (f y)] at ht
      linarith only [ht, hx', hy']
    obtain ⟨x, hx⟩ := exists_between (lt_add_of_pos_right a hpos)
    exact ⟨x, hball ((hclose x hx).trans_le (min_le_left _ _)), mem_sUnion.mpr ⟨_, hv, hx⟩⟩
  refine (dense_iInter_of_isOpen hopen hd).mono ?_
  intro x hx
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (mem_iInter.mp hx n)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU.1 x hxU
  exact ⟨δ, hδ, fun y hy ↦ (hU.2 y (hball hy) x hxU).trans hn⟩

/-- **Hitting an open set on an open time interval is open in the J1 topology.** Let
$U\subseteq\mathbb R^d$ be open and $s,t\geq 0$. In the space of $\mathbb R^d$-valued càdlàg
paths on $[0,\infty)$, the set of paths $x$ with $x(u)\in U$ for some $u\in(s,t)$ is open in
the J1 topology. The entry time may differ from path to path.

Source: derived here from the sequential J1 criterion. -/
theorem isOpen_hits_open {d : ℕ} {s t : ℝ≥0} {U : Set (Fin d → ℝ)} (hU : IsOpen U) :
    IsOpen {x : ReactionPath d | ∃ u ∈ Ioo s t, x u ∈ U} := by
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  intro y x h hx
  obtain ⟨u, hu, hxu⟩ := hx
  have hd := dense_continuity_times x.cadlag.isRightContinuous
  obtain ⟨T, hT, hc⟩ := hd.inter_open_nonempty (Ioi t) isOpen_Ioi nonempty_Ioi
  have huT : u < T := hu.2.trans hT
  have hT0 : 0 < T := (zero_le : 0 ≤ u).trans_lt huT
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU (x u) hxu
  obtain ⟨ρ, hρ, htime⟩ := Metric.isOpen_iff.mp isOpen_Ioo u hu
  filter_upwards [h T hT0 hc (min δ ρ) (lt_min hδ hρ)] with n hn
  obtain ⟨γ, hγt, hγx⟩ := hn
  let u' : Icc (0 : ℝ≥0) T := ⟨u, zero_le, huT.le⟩
  refine ⟨γ u', htime ?_, hb ((hγx u').trans_le (min_le_left _ _))⟩
  rw [Metric.mem_ball, NNReal.dist_eq]
  exact (hγt u').trans_le (min_le_right _ _)

private noncomputable def epsilon (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private lemma epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

private lemma coe_epsilon (n : ℕ) : (epsilon n : ℝ) = 1 / ((n : ℝ) + 1) := by
  simp only [epsilon, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast]

private lemma eval_le_iff_hits {d : ℕ} (x : ReactionPath d) (s : ℝ≥0) (j : Fin d) (a : ℝ) :
    x s j ≤ a ↔ ∀ n, ∃ u ∈ Ioo s (s + epsilon n), x u j < a + (epsilon n : ℝ) := by
  have hR := x.cadlag.isRightContinuous.continuous_comp (continuous_apply j)
  constructor
  · intro h n
    have he := NNReal.coe_pos.mpr (epsilon_pos n)
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hR s) _ he
    let q := min (epsilon n) δ.toNNReal
    have hq : 0 < q := lt_min (epsilon_pos n) (Real.toNNReal_pos.mpr hδ)
    obtain ⟨u, hsu, hu⟩ := exists_between (lt_add_of_pos_right s hq)
    have hu' : u < s + epsilon n := hu.trans_le (add_le_add_right (min_le_left _ _) _)
    have hdu : dist u s < δ := by
      have hqδ : (q : ℝ) ≤ δ := by
        have ht := NNReal.coe_le_coe.mpr (min_le_right (epsilon n) δ.toNNReal)
        rwa [Real.coe_toNNReal _ hδ.le] at ht
      have hh := NNReal.coe_lt_coe.mpr hu
      rw [NNReal.coe_add] at hh
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu.le))]
      linarith only [hh, hqδ]
    have hx : |x u j - x s j| < (epsilon n : ℝ) := hd hsu hdu
    exact ⟨u, ⟨hsu, hu'⟩, by linarith only [(abs_lt.mp hx).2, h]⟩
  · intro h
    by_contra! ha
    have hgap : 0 < (x s j - a) / 2 := by linarith only [ha]
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hR s) _ hgap
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hδ hgap)
    rw [← coe_epsilon] at hn
    obtain ⟨u, ⟨hsu, hu⟩, hv⟩ := h n
    have hdu : dist u s < δ := by
      have hh := NNReal.coe_lt_coe.mpr hu
      rw [NNReal.coe_add] at hh
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu.le))]
      linarith only [hh, hn.trans_le (min_le_left _ _)]
    have hx : |x u j - x s j| < (x s j - a) / 2 := hd hsu hdu
    linarith only [(abs_lt.mp hx).1, hv, hn.trans_le (min_le_right _ _)]

/-- **Evaluation of a càdlàg path is Borel measurable.** In the sequential J1 model, sampling
at any fixed nonnegative time is measurable from the path's Borel space to the real vector
state space. No continuity of a path at the sampling time is required.

Source: derived here by observing open sets on arbitrarily short intervals to the right. -/
theorem measurable_reactionPath_eval {d : ℕ} (s : ℝ≥0) :
    Measurable (fun x : ReactionPath d ↦ x s) := by
  apply Measurable.of_eval
  intro j
  apply measurable_of_Iic
  intro a
  have he : (fun x : ReactionPath d ↦ x s j) ⁻¹' Iic a =
      ⋂ n : ℕ, {x : ReactionPath d | ∃ u ∈ Ioo s (s + epsilon n),
        x u ∈ (fun v : Fin d → ℝ ↦ v j) ⁻¹' Iio (a + (epsilon n : ℝ))} := by
    ext x
    rw [mem_iInter]
    exact eval_le_iff_hits x s j a
  rw [he]
  exact MeasurableSet.iInter fun n ↦
    (isOpen_hits_open (isOpen_Iio.preimage (continuous_apply j))).measurableSet

end ProbabilityTheory.ReactionTimeChange
