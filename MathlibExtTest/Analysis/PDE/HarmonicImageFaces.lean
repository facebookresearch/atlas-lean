/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.PDE.HarmonicImageFaces
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

open Metric Set Real InnerProductSpace HarmonicImageFaces

-- Jiří Lebl, Basic Analysis II, v6.3, §10.6, Exercise 10.6.6, p. 133, https://www.jirka.org/ra/.
-- The plane is ℂ with its real metric. Apply the harmonic circle-mean identity, not the
-- holomorphic maximum-modulus theorem.
example {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {g : ℂ → ℝ}
    (hg : HarmonicOnNhd g U) {p : ℂ} (hp : p ∈ U) (hm : IsMaxOn g U p) :
    EqOn g (fun _ => g p) U := by
  refine submean_max hU hc hg.continuousOn hp hm (fun c h _ => ?_)
  obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp hU c h
  refine ⟨δ, hd, fun r hr => ?_⟩
  have hs : closedBall c |r| ⊆ U := by
    rw [abs_of_pos hr.1]; exact (closedBall_subset_ball hr.2).trans hb
  exact (hg.mono hs).circleAverage_eq.symm.le

-- The maximum norm has flat faces. This nonconstant harmonic map stays in one face of
-- its closed unit ball and attains its largest norm at every point of the open disk.
example : ∃ f : ℂ → ℝ × ℝ, HarmonicOnNhd f (ball 0 1) ∧
    (∀ z ∈ ball 0 1, ‖f z‖ = 1) ∧ ¬ EqOn f (fun _ => f 0) (ball 0 1) := by
  let L : ℂ →L[ℝ] ℝ × ℝ := (0 : ℂ →L[ℝ] ℝ).prod Complex.reCLM
  let f (z : ℂ) : ℝ × ℝ := (1, z.re)
  have hi : HarmonicOnNhd (id : ℂ → ℂ) (ball 0 1) := fun _ _ => analyticAt_id.harmonicAt
  have h := (harmonicOnNhd_const (s := ball (0 : ℂ) 1) ((1,0) : ℝ × ℝ)).add (hi.comp_CLM L)
  refine ⟨f, ?_, ?_, ?_⟩
  · convert h using 1; ext z <;> simp [L, f]
  · intro z hz; have hb := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    simpa [f, Prod.norm_def] using (max_eq_left hb.le)
  · intro he
    have hmem : (1 / 2 : ℂ) ∈ ball 0 1 := by rw [mem_ball_zero_iff, norm_div]; norm_num
    have hv := congrArg Prod.snd (he hmem); norm_num [f] at hv

-- The ball lies in the actual convex hull; neither a closure nor an openness assumption
-- on the image is used.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f : ℂ → F} (hf : HarmonicOnNhd f U)
    (hs : affineSpan ℝ (f '' U) = ⊤) {p : ℂ} (hp : p ∈ U) :
    ∃ δ > 0, ball (f p) δ ⊆ convexHull ℝ (f '' U) :=
  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (image_interior hU hc hf hs ⟨p, hp, rfl⟩))

-- Contact with one side of the unit square forces the first coordinate there throughout
-- the disk. The second coordinate need not be constant, as the example above shows.
example {f : ℂ → ℝ × ℝ} (hf : HarmonicOnNhd f (ball 0 1))
    (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ 1) (he : (f 0).1 = 1) :
    ∀ z ∈ ball 0 1, (f z).1 = 1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  have B (z : ℂ) (hz : z ∈ ball 0 1) : L (f z) ≤ 1 := by
    change (f z).1 ≤ 1
    exact (le_abs_self _).trans ((le_max_left |(f z).1| |(f z).2|).trans (hb z hz))
  exact supporting_face isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hf L B
    (mem_ball_self zero_lt_one) he

-- Into the Euclidean disk, two different interior sample values exclude any contact
-- with the unit circle. Only harmonicity, not complex differentiability, is assumed.
example {f : ℂ → ℂ} (hf : HarmonicOnNhd f (ball 0 1))
    (hb : ∀ z ∈ ball 0 1, ‖f z‖ ≤ 1) (hne : f 0 ≠ f (1 / 2)) :
    ∀ z ∈ ball 0 1, ‖f z‖ < 1 := by
  intro z hz; by_contra! h
  have hm : IsMaxOn (norm ∘ f) (ball 0 1) z := fun w hw => (hb w hw).trans h
  have c := strict_norm_max isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected hf hz hm
  have hh : (1 / 2 : ℂ) ∈ ball 0 1 := by rw [mem_ball_zero_iff, norm_div]; norm_num
  exact hne ((c (mem_ball_self zero_lt_one)).trans (c hh).symm)
