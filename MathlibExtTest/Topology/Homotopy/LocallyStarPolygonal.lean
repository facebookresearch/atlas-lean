/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.LocallyStarPolygonal
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # Tests of polygonal replacement inside, rather than merely near, the subspace -/

open Set Metric Topology
open scoped unitInterval

noncomputable section
namespace PolygonalPathTest

private abbrev axis (i : Bool) : Set (ℝ × ℝ) :=
  if i then {x | x.1 = 0} else {x | x.2 = 0}
private abbrev axes := ⋃ i, axis i
private lemma mem_axes (x : ℝ × ℝ) : x ∈ axes ↔ x.1 = 0 ∨ x.2 = 0 := by
  simp [axes, axis, or_comm]
private lemma closed_axis (i : Bool) : IsClosed (axis i) := by
  cases i
  · exact isClosed_eq continuous_snd continuous_const
  · exact isClosed_eq continuous_fst continuous_const
private lemma convex_axis (i : Bool) : Convex ℝ (axis i) := by
  intro x hx y hy a b _ _ _
  cases i
  · change x.2 = 0 at hx; change y.2 = 0 at hy
    change a * x.2 + b * y.2 = 0; simp [hx, hy]
  · change x.1 = 0 at hx; change y.1 = 0 at hy
    change a * x.1 + b * y.1 = 0; simp [hx, hy]

private abbrev east : axes := ⟨(1, 0), (mem_axes _).mpr (Or.inr rfl)⟩
private abbrev north : axes := ⟨(0, 1), (mem_axes _).mpr (Or.inl rfl)⟩
private abbrev corner : axes := ⟨(0, 0), (mem_axes _).mpr (Or.inl rfl)⟩
private def bend : Path east north :=
  (Path.segmentIn east corner (((convex_axis false).segment_subset rfl rfl).trans
    (subset_iUnion axis false))).trans
    (Path.segmentIn corner north (((convex_axis true).segment_subset rfl rfl).trans
      (subset_iUnion axis true)))
private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- The straight chord is impossible: its midpoint misses both axes. Nevertheless
-- every path between the endpoints has an endpoint-fixed polygonal replacement.
example : Nonempty (Path east north) ∧
    (¬ ∃ p : Path east north, ∀ t, (p t).val = Path.segment east.val north.val t) ∧
    ∀ p : Path east north, ∃ q, Path.SegmentGenerated q ∧ p.Homotopic q := by
  refine ⟨⟨bend⟩, ?_, fun p => Set.exists_polygonal_path_iUnion_of_finite axis closed_axis
    convex_axis p⟩
  rintro ⟨p, hp⟩
  have h := (mem_axes _).mp (p half).property
  rw [hp half, Path.segment_apply, AffineMap.lineMap_apply_module] at h
  rcases h with h | h <;> norm_num [east, north, half, Prod.smul_fst, Prod.smul_snd] at h

private abbrev puncture : Set ℂ := {z | z ≠ 0}
private abbrev expP : C(ℂ, puncture) := ⟨_, Complex.isCoveringMap_exp.continuous⟩
private abbrev period : ℂ := 2 * Real.pi * Complex.I
private def turn : Path (expP 0) (expP 0) :=
  ((Path.segment (0 : ℂ) period).map expP.continuous).cast rfl (by
    apply Subtype.ext; change Complex.exp 0 = Complex.exp period
    rw [Complex.exp_zero, Complex.exp_two_pi_mul_I])

-- Homotoping a positive full turn to a polygon does not discard its winding.
-- The exponential lift of the polygon starting at zero ends at 2πi, not zero.
example : ∃ q : Path (expP 0) (expP 0), Path.SegmentGenerated q ∧ turn.Homotopic q ∧
    (Complex.isCoveringMap_exp.monodromy (.mk q) ⟨0, rfl⟩).val = period ∧
    ¬ q.Homotopic (Path.refl _) := by
  have ho : IsOpen puncture := isClosed_singleton.isOpen_compl
  obtain ⟨q, poly, hom⟩ := ho.exists_polygonal_path turn
  have ht : (Complex.isCoveringMap_exp.monodromy (.mk turn) ⟨0, rfl⟩).val = period :=
    (Complex.isCoveringMap_exp.monodromy_eq_apply_one (Γ := (Path.segment 0 period).toContinuousMap)
      rfl (Path.segment 0 period).source).trans (Path.segment 0 period).target
  have eq := Path.Homotopic.Quotient.eq.mpr hom
  rw [eq] at ht
  refine ⟨q, poly, hom, ht, fun h => ?_⟩
  rw [Path.Homotopic.Quotient.eq.mpr h] at ht
  change (Complex.isCoveringMap_exp.monodromy (.refl _) ⟨0, rfl⟩).val = period at ht
  rw [Complex.isCoveringMap_exp.monodromy_refl] at ht
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) ht.symm

-- Path connectedness is not enough: the strict convexity of the round circle forces
-- any straight segment in it to have equal endpoints. The same holds for every finite word.
private abbrev circleSet : Set ℂ := sphere 0 1
private lemma circle_endpoints {a b : circleSet} {p : Path a b} (h : Path.SegmentGenerated p) :
    a = b := by
  induction h with
  | @straight a b p hp =>
    apply Subtype.ext; by_contra hn
    have hm := openSegment_subset_ball_of_ne (sphere_subset_closedBall a.property)
      (sphere_subset_closedBall b.property) hn (midpoint_mem_openSegment (𝕜 := ℝ) a.val b.val)
    have hs := (p half).property
    change (p half).val ∈ sphere (0 : ℂ) 1 at hs
    rw [hp, Path.segment_apply, show half.val = 1 / 2 from rfl, lineMap_one_half] at hs
    exact (not_lt_of_ge (mem_sphere.mp hs).ge) (mem_ball.mp hm)
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma circle_not_locally_star : ¬ Set.HasStarNeighborhoods circleSet := by
  intro h
  let a : circleSet := ⟨1, by simp [circleSet]⟩
  let b : circleSet := ⟨-1, by simp [circleSet]⟩
  have : PathConnectedSpace circleSet := inferInstanceAs (PathConnectedSpace Circle)
  obtain ⟨q, hq, _⟩ := h.exists_polygonal (PathConnectedSpace.somePath a b)
  have e := congrArg Subtype.val (circle_endpoints hq)
  change (1 : ℂ) = -1 at e; norm_num at e

-- Every singleton of the circle is closed and convex in the plane. Their union is
-- the circle, so the locally finite condition cannot be deleted from the union theorem.
example : let C := fun z : circleSet => ({z.val} : Set ℂ)
    (∀ z, IsClosed (C z) ∧ Convex ℝ (C z)) ∧ (⋃ z, C z) = circleSet ∧ ¬ LocallyFinite C := by
  intro C
  have eq : ⋃ z, C z = circleSet := by
    ext x; constructor
    · intro hx; obtain ⟨z, hz⟩ := mem_iUnion.mp hx
      exact (show x = z.val from hz) ▸ z.property
    · intro hx; exact mem_iUnion.mpr ⟨⟨x, hx⟩, rfl⟩
  refine ⟨fun _ => ⟨isClosed_singleton, convex_singleton _⟩, eq, fun h => ?_⟩
  exact circle_not_locally_star (eq ▸ h.hasStarNeighborhoods_iUnion (fun _ => isClosed_singleton)
    (fun _ => convex_singleton _))

end PolygonalPathTest
