/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.MongePoint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orthocentric tetrahedra

A tetrahedron with two pairs of opposite edges orthogonal also has the third pair orthogonal.
Orthocentricity is equivalent to equality of the three sums of squared opposite-edge lengths.
The four altitudes of an orthocentric tetrahedron meet at its Monge point, the reflection of
its circumcenter in its centroid.

## References

* A. L. Edmonds, M. Hajja and H. Martini, *Orthocentric simplices and their centers*,
  Results in Mathematics 47 (2005), §1.1, §2 and Theorem 3.1(a).
-/

open scoped RealInnerProductSpace
open Affine AffineSubspace Set

namespace MathlibExt.Geometry.Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem oppositeDistSq_sub (a b c d : P) :
    dist a c ^ 2 + dist b d ^ 2 - (dist a d ^ 2 + dist b c ^ 2) =
      -2 * ⟪b -ᵥ a, d -ᵥ c⟫ := by
  rw [dist_comm a c, dist_comm a d]
  simp only [dist_eq_norm_vsub V]
  have h (x y : P) : x -ᵥ y = (x -ᵥ a) - (y -ᵥ a) :=
    (vsub_sub_vsub_cancel_right x y a).symm
  rw [h b d, h b c, h d c, norm_sub_sq_real, norm_sub_sq_real,
    inner_sub_right]
  ring

/-- A tetrahedron is orthocentric when each of the three pairs of opposite edges is orthogonal.
The vertices are indexed `0, 1, 2, 3` and are affinely independent because `s` is a simplex. -/
@[expose] public def IsOrthocentricTetrahedron (s : Simplex ℝ P 3) : Prop :=
  ⟪s.points 1 -ᵥ s.points 0, s.points 3 -ᵥ s.points 2⟫ = 0 ∧
  ⟪s.points 2 -ᵥ s.points 0, s.points 3 -ᵥ s.points 1⟫ = 0 ∧
  ⟪s.points 3 -ᵥ s.points 0, s.points 2 -ᵥ s.points 1⟫ = 0

private theorem distSq_identities (s : Simplex ℝ P 3) :
    let a := s.points 0
    let b := s.points 1
    let c := s.points 2
    let d := s.points 3
    let x := dist a b ^ 2 + dist c d ^ 2
    let y := dist a c ^ 2 + dist b d ^ 2
    let z := dist a d ^ 2 + dist b c ^ 2
    (y - z = -2 * ⟪b -ᵥ a, d -ᵥ c⟫) ∧
    (x - z = -2 * ⟪c -ᵥ a, d -ᵥ b⟫) ∧
    (x - y = -2 * ⟪d -ᵥ a, c -ᵥ b⟫) := by
  dsimp only
  refine ⟨oppositeDistSq_sub _ _ _ _, ?_, ?_⟩
  · simpa only [dist_comm (s.points 2) (s.points 1)] using
      oppositeDistSq_sub (s.points 0) (s.points 2) (s.points 1) (s.points 3)
  · simpa only [dist_comm (s.points 3) (s.points 2), dist_comm (s.points 3) (s.points 1)] using
      oppositeDistSq_sub (s.points 0) (s.points 3) (s.points 1) (s.points 2)

/-- A tetrahedron is orthocentric if and only if edges `01` and `23` are orthogonal and
edges `02` and `13` are orthogonal. -/
public theorem isOrthocentricTetrahedron_iff_two_pairs (s : Simplex ℝ P 3) :
    IsOrthocentricTetrahedron s ↔
    ⟪s.points 1 -ᵥ s.points 0, s.points 3 -ᵥ s.points 2⟫ = 0 ∧
    ⟪s.points 2 -ᵥ s.points 0, s.points 3 -ᵥ s.points 1⟫ = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := distSq_identities s
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨ha, hb⟩ => ⟨ha, hb, by linarith only [h₁, h₂, h₃, ha, hb]⟩⟩

/-- A tetrahedron is orthocentric if and only if the sums of the squared edge lengths of
`01` and `23`, of `02` and `13`, and of `03` and `12` are all equal. -/
public theorem isOrthocentricTetrahedron_iff_sq_dist (s : Simplex ℝ P 3) :
    IsOrthocentricTetrahedron s ↔
      (dist (s.points 0) (s.points 1) ^ 2 + dist (s.points 2) (s.points 3) ^ 2 =
        dist (s.points 0) (s.points 2) ^ 2 + dist (s.points 1) (s.points 3) ^ 2) ∧
      (dist (s.points 0) (s.points 2) ^ 2 + dist (s.points 1) (s.points 3) ^ 2 =
        dist (s.points 0) (s.points 3) ^ 2 + dist (s.points 1) (s.points 2) ^ 2) := by
  obtain ⟨h₁, h₂, h₃⟩ := distSq_identities s
  rw [isOrthocentricTetrahedron_iff_two_pairs]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith only [h₁, h₂, h₃, ha, hb]

private theorem exists_complement_pair (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : ∃ l : Fin 4, i ≠ l ∧ j ≠ l ∧ k ≠ l ∧
      ({j, k}ᶜ : Finset (Fin 4)) = {i, l} := by
  -- The sum of the four indices is `2` modulo `4`.
  have h : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      let d := 2 - a - b - c
      a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ ({b, c}ᶜ : Finset (Fin 4)) = {a, d} := by decide
  exact ⟨2 - i - j - k, h i j k hij hik hjk⟩

/-- For an orthocentric tetrahedron, the direction vectors of any two opposite edges
are orthogonal, independently of the ordering of the four distinct vertices. -/
public theorem IsOrthocentricTetrahedron.inner_opposite_eq_zero {s : Simplex ℝ P 3}
    (hs : IsOrthocentricTetrahedron s) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ⟪s.points b -ᵥ s.points a, s.points d -ᵥ s.points c⟫ = 0 := by
  obtain ⟨h₁, h₂⟩ := (isOrthocentricTetrahedron_iff_sq_dist s).1 hs
  have h0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
  have h1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
  have h2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
  have h3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
  have h := oppositeDistSq_sub (s.points a) (s.points b) (s.points c) (s.points d)
  have hcomm (i j : Fin 4) : dist (s.points i) (s.points j) ^ 2 =
      dist (s.points j) (s.points i) ^ 2 := by rw [dist_comm (s.points i) (s.points j)]
  have h10 := hcomm 1 0
  have h20 := hcomm 2 0
  have h21 := hcomm 2 1
  have h30 := hcomm 3 0
  have h31 := hcomm 3 1
  have h32 := hcomm 3 2
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> try contradiction
  all_goals
    dsimp only at ⊢
    simp only [h0, h1, h2, h3] at h ⊢
    linarith only [h, h₁, h₂, h10, h20, h21, h30, h31, h32]

private theorem inner_mongePoint_vertex_edge {s : Simplex ℝ P 3}
    (hs : IsOrthocentricTetrahedron s) {i j k : Fin 4}
    (hij : i ≠ j) (hik : i ≠ k) : ⟪s.mongePoint -ᵥ s.points i, s.points j -ᵥ s.points k⟫ = 0 := by
  by_cases hjk : j = k
  · simp [hjk]
  obtain ⟨l, hil, hjl, hkl, hp⟩ := exists_complement_pair i j k hij hik hjk
  let p := ({j, k}ᶜ : Finset (Fin 4)).centroid ℝ s.points
  have hM : ⟪s.mongePoint -ᵥ p, s.points j -ᵥ s.points k⟫ = 0 :=
    s.inner_mongePoint_vsub_face_centroid_vsub (i₁ := j) (i₂ := k)
  have hP : ⟪p -ᵥ s.points i, s.points j -ᵥ s.points k⟫ = 0 := by
    simp only [p, hp, Finset.centroid_pair, vadd_vsub, real_inner_smul_left,
      hs.inner_opposite_eq_zero hil hik hij hkl.symm hjl.symm (Ne.symm hjk), mul_zero]
  rw [← vsub_add_vsub_cancel s.mongePoint p (s.points i), inner_add_left, hM, hP, add_zero]

open scoped Pointwise in
/-- The Monge point of an orthocentric tetrahedron belongs to the altitude from every vertex.
Each altitude is the line through that vertex in the tetrahedron's affine span perpendicular to
its opposite face. -/
public theorem IsOrthocentricTetrahedron.mongePoint_mem_altitude {s : Simplex ℝ P 3}
    (hs : IsOrthocentricTetrahedron s) (i : Fin 4) : s.mongePoint ∈ s.altitude i := by
  rw [s.altitude_def, mem_inf_iff]
  refine ⟨?_, s.mongePoint_mem_affineSpan⟩
  rw [mem_mk', direction_affineSpan, Submodule.mem_orthogonal', vectorSpan_def]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    exact inner_mongePoint_vertex_edge hs (by simpa [ne_comm] using hj)
      (by simpa [ne_comm] using hk)
  | zero => simp
  | add u v hu hv h₁ h₂ => simp only [inner_add_right, h₁, h₂, add_zero]
  | smul c u hu h => simp only [real_inner_smul_right, h, mul_zero]

/-- In an orthocentric tetrahedron the reflection of the circumcenter `O` in the centroid `G`
belongs to all four altitudes. In point-vector notation this point is `2 • (G -ᵥ O) +ᵥ O`. -/
public theorem IsOrthocentricTetrahedron.reflected_circumcenter_mem_altitude
    {s : Simplex ℝ P 3} (hs : IsOrthocentricTetrahedron s) (i : Fin 4) :
    (2 : ℝ) • (s.centroid -ᵥ s.circumcenter) +ᵥ s.circumcenter ∈ s.altitude i := by
  have h : s.mongePoint = (2 : ℝ) • (s.centroid -ᵥ s.circumcenter) +ᵥ s.circumcenter := by
    rw [s.mongePoint_eq_smul_vsub_vadd_circumcenter]
    norm_num [Simplex.centroid]
  rw [← h]
  exact hs.mongePoint_mem_altitude i

/-- In an orthocentric tetrahedron a point on all four altitudes must be the Monge point.
No ambient dimension hypothesis is needed because the altitudes lie in its affine span. -/
public theorem IsOrthocentricTetrahedron.eq_mongePoint_of_mem_all_altitudes
    {s : Simplex ℝ P 3} (hs : IsOrthocentricTetrahedron s) {q : P}
    (hq : ∀ i : Fin 4, q ∈ s.altitude i) : q = s.mongePoint := by
  apply Simplex.eq_mongePoint_of_forall_mem_mongePlane (i₁ := (0 : Fin 4))
  intro j hj
  let i : Fin 4 := if j = 1 then 2 else 1
  have choose_face : ∀ j : Fin 4, 0 ≠ j →
      let i : Fin 4 := if j = 1 then 2 else 1
      0 ≠ i ∧ j ≠ i := by decide
  obtain ⟨hi0, hij⟩ := choose_face j hj
  change 0 ≠ i at hi0
  change j ≠ i at hij
  have hv := vsub_mem_direction (hq i) (hs.mongePoint_mem_altitude i)
  rw [s.direction_altitude, Submodule.mem_inf] at hv
  have hedge : s.points 0 -ᵥ s.points j ∈ vectorSpan ℝ (s.points '' {i}ᶜ) := by
    apply vsub_mem_vectorSpan
    · exact Set.mem_image_of_mem _ (by simpa using hi0)
    · exact Set.mem_image_of_mem _ (by simpa using hij)
  rw [← vsub_right_mem_direction_iff_mem s.mongePoint_mem_mongePlane,
    s.direction_mongePlane, Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact ⟨Submodule.inner_left_of_mem_orthogonal hedge hv.1, hv.2⟩

/-- The four altitudes of an orthocentric tetrahedron have exactly one common point. -/
public theorem IsOrthocentricTetrahedron.existsUnique_mem_all_altitudes
    {s : Simplex ℝ P 3} (hs : IsOrthocentricTetrahedron s) :
    ∃! q : P, ∀ i : Fin 4, q ∈ s.altitude i :=
  ⟨s.mongePoint, hs.mongePoint_mem_altitude, fun _ hq => hs.eq_mongePoint_of_mem_all_altitudes hq⟩

end MathlibExt.Geometry.Euclidean
