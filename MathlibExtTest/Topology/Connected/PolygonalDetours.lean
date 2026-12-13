/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Connected.PolygonalDetours.Euclidean
import MathlibExt.Topology.Connected.PolygonalDetours.Measure
import MathlibExt.Topology.Connected.PolygonalDetours.Sharp
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic

/-!
# Closed legs, codimension, simultaneous endpoints and unattained lengths
-/

noncomputable section
open Set Metric Module MeasureTheory Topology.PolygonalDetours
namespace PolygonalDetourTest

example (K : Set ℝ) (hK : IsClosed K) : IsClosed {z | z ∈ shadow K (-1 : ℝ)} :=
  closed_shadow hK _
-- An endpoint lying on the obstacle makes every prospective segment bad.
example (p : ℝ) : shadow {p} p = univ := eq_univ_iff_forall.mpr fun z =>
  ⟨p, left_mem_segment ℝ p z, rfl⟩
-- The shadow of a point need not be all of the line through it.
example : (2 : ℝ) ∈ shadow ({1} : Set ℝ) 0 ∧ (-1 : ℝ) ∉ shadow ({1} : Set ℝ) 0 := by
  constructor
  · refine ⟨1, ?_, rfl⟩; rw [segment_eq_Icc (by norm_num)]; constructor <;> norm_num
  · rintro ⟨x,hx,rfl : x = 1⟩; rw [segment_symm, segment_eq_Icc (by norm_num)] at hx
    norm_num at hx
example (D : Set (EuclideanSpace ℝ (Fin 2))) (hD : D.Countable)
    (x y : EuclideanSpace ℝ (Fin 2)) (hx : x ∉ D) (hy : y ∉ D) :
    ∃ z, range ((Path.segment x z).trans (Path.segment z y)) ⊆ Dᶜ :=
  (plane_points hD).2 x hx y hy
example {n : ℕ} (F : ℕ → AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ n) :
    IsPathConnected (⋃ i, (F i : Set (EuclideanSpace ℝ (Fin n))))ᶜ :=
  (euclidean_flats F gap).1
example (F : Empty → AffineSubspace ℝ ℝ) (P : Set ℝ) : bends P F = univ := by
  apply eq_univ_iff_forall.mpr; intro z; exact mem_bends.mpr
    ⟨fun i => isEmptyElim i, fun _ _ i => isEmptyElim i⟩
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ℕ → AffineSubspace ℝ E) (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) :
    Dense (bends ∅ F) := (generic_bends F countable_empty gap (by simp)).1
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : ℕ → AffineSubspace ℝ E) (gap : ∀ i, finrank ℝ (F i).direction + 2 ≤ finrank ℝ E) :
    μ (bends ∅ F)ᶜ = 0 := null_bad_bends μ F countable_empty gap (by simp)
-- The codimension-one analogue fails: a deleted point separates the real line.
example : ¬ ∃ z : ℝ, range ((Path.segment (-1) z).trans (Path.segment z 1)) ⊆ ({0}ᶜ : Set ℝ) := by
  rintro ⟨z,good⟩; rw [Path.trans_range, Path.range_segment, Path.range_segment] at good
  apply (show (0 : ℝ) ∉ ({0}ᶜ : Set ℝ) by simp) (good ?_)
  rcases le_total 0 z with h | h
  · left; rw [segment_eq_Icc (by linarith)]; exact ⟨by norm_num,h⟩
  · right; rw [segment_eq_Icc (by linarith)]; exact ⟨h,by norm_num⟩
example : bends ({0}ᶜ : Set ℝ) (fun _ : Unit => ({0} : AffineSubspace ℝ ℝ)) = ∅ := no_universal
example (x : EuclideanSpace ℝ (Fin 2)) (hx : x ≠ 0) :
    IsGLB (costs {0}ᶜ x (-x)) (dist x (-x)) ∧ dist x (-x) ∉ costs {0}ᶜ x (-x) :=
  puncture_infimum (by simp) hx
example (x y : ℝ) : dist x y ∈ costs univ x y := (attained_iff univ x y).mpr (subset_univ _)

end PolygonalDetourTest
