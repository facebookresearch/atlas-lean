/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.CocompactMap
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Paths to the Alexandroff point and ambient proper rays -/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped OnePoint NNReal ENNReal

namespace RayAccessibility

variable {X : Type*} [TopologicalSpace X]

private lemma lift_finite {A : Type*} [TopologicalSpace A] (f : A → OnePoint X)
    (hc : Continuous f) (hn : ∀ a, f a ≠ OnePoint.infty) :
    ∃ g : C(A, X), ∀ a, (g a : OnePoint X) = f a := by
  have ex (a : A) : f a ∈ range (OnePoint.some : X → OnePoint X) := by
    by_contra h; exact hn a (OnePoint.notMem_range_coe_iff.mp h)
  choose g hg using ex
  refine ⟨⟨g,OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff.mpr ?_⟩,hg⟩
  exact hc.congr (fun a ↦ (hg a).symm)

private def timeIso := ENNReal.orderIsoUnitIntervalBirational

private lemma time_zero : timeIso 0 = (0 : I) := timeIso.map_bot
private lemma time_top : timeIso ⊤ = (1 : I) := timeIso.map_top

/-- **A finite point is joined to infinity exactly when it starts a proper ray.**

For a Hausdorff space $X$, a point $x$ is joined to the added point in the one-point extension
of $X$ if and only if there is a continuous ray $r:[0,\infty)\to X$ starting at $x$ that
eventually leaves every compact subset of $X$. Equivalently compact sets have compact inverse
images under $r$. The ray need not be an embedding; properness is required in the ambient space.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
*Elementary Topology: Problem Textbook*, §19′2x–3x, 19.Kx and 19.Nx, p. 102, on one-point
compactifications and extension of proper maps. Those exercises do not state this path test. -/
theorem joined_infty_iff [T2Space X] (x : X) : Joined (x : OnePoint X) OnePoint.infty ↔
    ∃ r : CocompactMap ℝ≥0 X, r 0 = x := by
  constructor
  · rintro ⟨p⟩
    let T := {t : I | p t = OnePoint.infty}
    have ht : IsClosed T := OnePoint.isClosed_infty.preimage p.continuous
    obtain ⟨b,hb,first⟩ := ht.isCompact.exists_isLeast (show T.Nonempty from ⟨1,p.target⟩)
    have bp : 0 < b := lt_of_le_of_ne (show 0 ≤ b from bot_le) (by
      rintro rfl; exact (OnePoint.coe_ne_infty x) (p.source.symm.trans hb))
    let time (t : ℝ≥0∞) := b * timeIso t
    have hc : Continuous time := continuous_const.mul timeIso.continuous
    have hlt (t : ℝ≥0) : time t < b := by
      have h1 : timeIso (t : ℝ≥0∞) < 1 := time_top ▸ timeIso.strictMono ENNReal.coe_lt_top
      change (b : ℝ) * (timeIso (t : ℝ≥0∞) : ℝ) < b
      exact mul_lt_of_lt_one_right bp h1
    obtain ⟨g,hg⟩ := lift_finite (fun t : ℝ≥0 ↦ p (time t))
      (p.continuous.comp (hc.comp ENNReal.continuous_coe)) (fun t he ↦ (hlt t).not_ge (first he))
    have htend : Tendsto (fun t : ℝ≥0 ↦ p (time t)) atTop (𝓝 OnePoint.infty) := by
      have e : p (time ⊤) = OnePoint.infty := by
        simpa only [time,time_top,mul_one] using (show p b = OnePoint.infty from hb)
      have H : Tendsto (fun t : ℝ≥0 ↦ p (time t)) atTop (𝓝 (p (time ⊤))) :=
        ((p.continuous.comp hc).tendsto _).comp (ENNReal.tendsto_coe_nhds_top.mpr tendsto_id)
      rwa [e] at H
    have esc : Tendsto g atTop (cocompact X) := by
      rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
      exact htend.congr (fun t ↦ (hg t).symm)
    refine ⟨⟨g,by change Tendsto g _ _; rwa [cocompact_eq_atTop]⟩,OnePoint.coe_injective ?_⟩
    change (g 0 : OnePoint X) = (x : OnePoint X); simpa [time,time_zero] using hg 0
  · rintro ⟨r,hx⟩
    let e : OnePoint ℝ≥0 ≃ₜ ℝ≥0∞ := OnePoint.equivOfIsEmbeddingOfRangeEq ⊤ _ ENNReal.isEmbedding_coe
      (by ext z; exact ⟨fun ⟨a,he⟩ ↦ he ▸ ENNReal.coe_ne_top,fun hz ↦ ⟨_,ENNReal.coe_toNNReal hz⟩⟩)
    have j : Joined ((0 : ℝ≥0) : OnePoint ℝ≥0) OnePoint.infty := by
      have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by norm_num⟩)
      let E := e.trans timeIso.toHomeomorph
      simpa using (PathConnectedSpace.joined (X := I) (E ((0 : ℝ≥0) : OnePoint ℝ≥0))
        (E OnePoint.infty)).map
        E.symm.continuous
    have jm := j.map (OnePoint.continuous_map r.continuous (by simpa using cocompact_tendsto r))
    change Joined ((r 0 : X) : OnePoint X) OnePoint.infty at jm; rwa [hx] at jm

/-- **Which finite path components merge at the Alexandroff point.**

In the one-point extension of a Hausdorff space $X$, two finite points $x,y$ are joined
exactly when they are already joined in $X$ or both start continuous rays proper in $X$.
Thus adjoining infinity merges the ray-accessible components into one component with the
added point. This is about paths, not connected components of complements of compact cuts.

Source: Derived here from the ray criterion in connection with Viro et al., *Elementary
Topology: Problem Textbook*, §19′2x–3x, pp. 101–102 (ordinary one-point and proper-map context). -/
theorem joined_finite_iff [T2Space X] (x y : X) : Joined (x : OnePoint X) (y : OnePoint X) ↔
    Joined x y ∨ ((∃ r : CocompactMap ℝ≥0 X, r 0 = x) ∧ ∃ r : CocompactMap ℝ≥0 X, r 0 = y) := by
  constructor
  · rintro ⟨p⟩; by_cases hit : ∃ t, p t = OnePoint.infty
    · obtain ⟨t,ht⟩ := hit
      have a : Joined (p 0) (p t) := ⟨p.subpath 0 t⟩
      have b : Joined (p 1) (p t) := ⟨p.subpath 1 t⟩
      rw [p.source,ht] at a; rw [p.target,ht] at b
      exact Or.inr ⟨(joined_infty_iff x).mp a,(joined_infty_iff y).mp b⟩
    · obtain ⟨g,hg⟩ := lift_finite p p.continuous (not_exists.mp hit)
      exact Or.inl ⟨⟨g,OnePoint.coe_injective ((hg 0).trans p.source),
        OnePoint.coe_injective ((hg 1).trans p.target)⟩⟩
  · rintro (h | ⟨a,b⟩)
    · exact h.map OnePoint.continuous_coe
    · exact ((joined_infty_iff x).mpr a).trans ((joined_infty_iff y).mpr b).symm

end RayAccessibility
