/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Geometry.Euclidean.Sphere.Basic
import MathlibExt.Geometry.Euclidean.PolygonalTorus

/-! Client tests for regular polygonal tori. -/

open EuclideanGeometry

-- The vertices 1 and 2 belong to the respective factors, with signed scales 1 and -2.
private theorem norm_sq_of_signed_scales : ‖WithLp.toLp 2 (![1, 2] : Fin 2 → ℂ)‖ ^ 2 = 5 := by
  have hz : WithLp.toLp 2 (![1, 2] : Fin 2 → ℂ) ∈
      regularPolygonalTorus ![2, 4] ![1, -2] := by
    apply mem_regularPolygonalTorus.mpr
    intro i
    fin_cases i
    · exact ⟨1, Polynomial.one_mem_nthRootsFinset (by decide), by simp⟩
    · refine ⟨-1, (Polynomial.mem_nthRootsFinset (by decide) 1).mpr ?_, ?_⟩
      · norm_num
      · norm_num
  have h := norm_sq_of_mem_regularPolygonalTorus hz
  norm_num [Fin.sum_univ_two] at h
  exact h

-- A single zero-sided factor makes the whole product empty.
private theorem empty_of_zero_side_count : ¬ (regularPolygonalTorus (![2, 0] : Fin 2 → ℕ) ![1, 1]).Nonempty := by
  rw [regularPolygonalTorus_nonempty_iff]
  intro h
  exact (Nat.lt_irrefl 0) (h 1)

-- A single factor of scale one with three sides contains the point 1.
private theorem three_sides_contains_one :
    EuclideanSpace.single (0 : Fin 1) (1 : ℂ) ∈ regularPolygonalTorus ![3] ![1] := by
  rw [mem_regularPolygonalTorus]
  intro i
  fin_cases i
  exact ⟨1, Polynomial.one_mem_nthRootsFinset (by decide), by simp⟩

-- A product with no factors still contains its empty tuple.
private theorem empty_product_nonempty : (regularPolygonalTorus (fun _ : Fin 0 => 0) (fun _ => 0)).Nonempty := by
  exact regularPolygonalTorus_nonempty_iff.mpr Fin.elim0

-- The endpoints 0 and 1 of a real unit segment have distinct images at distance one.
private theorem unit_segment_embeds :
    ∃ (n : ℕ) (_ : 0 < n) (m : Fin n → ℕ) (r : Fin n → ℝ)
      (a b : EuclideanSpace ℂ (Fin n)),
      (∀ i, 2 ≤ m i) ∧ (∀ i, 0 < r i) ∧
      a ∈ regularPolygonalTorus m r ∧ b ∈ regularPolygonalTorus m r ∧ dist a b = 1 := by
  classical
  let e := EuclideanSpace.equiv (Fin 1) ℝ
  let q : EuclideanSpace ℝ (Fin 1) := e.symm ![1]
  let X : Finset (EuclideanSpace ℝ (Fin 1)) := {0, q}
  have hq : ‖q‖ = 1 := by simp [q, e, EuclideanSpace.norm_eq]
  have hne : (0 : EuclideanSpace ℝ (Fin 1)) ≠ q := by
    intro h
    simp [← h] at hq
  have hrange : Set.range ![(0 : EuclideanSpace ℝ (Fin 1)), q] = (X : Set _) := by
    ext x
    simp [X, Matrix.range_cons, or_comm]
  have hX := (affineIndependent_of_ne ℝ hne).range
  rw [hrange] at hX
  obtain ⟨n, hn, m, r, f, hm, hr, hf, hmem⟩ := exists_isometry_mem_regularPolygonalTorus X hX
  let a : X := ⟨0, by simp [X]⟩
  let b : X := ⟨q, by simp [X]⟩
  refine ⟨n, hn, m, r, f a, f b, hm, hr, hmem a, hmem b, ?_⟩
  rw [hf.dist_eq]
  change dist (0 : EuclideanSpace ℝ (Fin 1)) q = 1
  simpa only [dist_zero_left] using hq

-- The three equally spaced points 0, 1, and 2 on a line cannot have images on a torus.
open scoped Classical in
private theorem collinear_triple_does_not_embed {n : ℕ} (m : Fin n → ℕ) (r : Fin n → ℝ) :
    let p (t : ℝ) := EuclideanSpace.single (0 : Fin 1) t
    let X : Finset (EuclideanSpace ℝ (Fin 1)) := {p 0, p 1, p 2}
    ¬ ∃ f : X → EuclideanSpace ℂ (Fin n), Isometry f ∧ ∀ x, f x ∈ regularPolygonalTorus m r := by
  intro p X ⟨f, hf, hmem⟩
  let a : X := ⟨p 0, by simp [X]⟩
  let b : X := ⟨p 1, by simp [X]⟩
  let c : X := ⟨p 2, by simp [X]⟩
  have hab : dist (f a) (f b) = 1 := by
    rw [hf.dist_eq]
    change dist (p 0) (p 1) = 1
    norm_num [p, Real.dist_eq]
  have hbc : dist (f b) (f c) = 1 := by
    rw [hf.dist_eq]
    change dist (p 1) (p 2) = 1
    norm_num [p, Real.dist_eq]
  have hac : dist (f a) (f c) = 2 := by
    rw [hf.dist_eq]
    change dist (p 0) (p 2) = 2
    norm_num [p, Real.dist_eq]
  let s : Sphere (EuclideanSpace ℂ (Fin n)) := ⟨0, Real.sqrt (∑ i, r i ^ 2)⟩
  have hs (x : X) : f x ∈ s := by
    apply mem_sphere.mpr
    change dist (f x) 0 = Real.sqrt (∑ i, r i ^ 2)
    rw [dist_zero_right]
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (r i))]
    exact norm_sq_of_mem_regularPolygonalTorus (hmem x)
  have hbtw : Sbtw ℝ (f a) (f b) (f c) :=
    ⟨dist_add_dist_eq_iff.mp (by linarith), (dist_pos.mp (by linarith)).symm,
      dist_pos.mp (by linarith)⟩
  exact (mem_sphere'.mp (hs b)).not_lt (s.dist_center_lt_radius_of_sbtw (hs a) (hs c) hbtw)
