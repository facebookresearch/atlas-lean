/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import MathlibExt.Geometry.Euclidean.AngleBisector
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Steiner–Lehmus theorem

The internal angle bisectors from two vertices of a triangle have equal lengths exactly when
those vertices have equal opposite side lengths. The angle bisector theorem and Stewart's
identity give the squared length of each bisector in terms of the three sides.

## References

* K. S. Kedlaya, *Geometry Unbound*, January 2006, §7.9, Problem 2, p. 64, asks for the
  Steiner–Lehmus theorem by Stewart's formula.
* J. Steiner, *Elementare Lösung einer Aufgabe über das ebene und sphärische Dreieck*,
  Journal für die reine und angewandte Mathematik 28 (1844), 375–379, Aufgabe I and its first
  solution, pp. 375–376, https://doi.org/10.1515/crll.1844.28.375.
-/

open EuclideanGeometry

namespace MathlibExt.Geometry.Euclidean

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

private theorem ordered_independent (t : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) :
    AffineIndependent ℝ (fun k : Fin 3 => if k = 0 then t.points (σ 0)
      else if k = 1 then t.points (σ 1) else t.points (σ 2)) := by
  convert t.independent.comp_embedding σ.toEmbedding using 1
  funext k
  fin_cases k <;> rfl

private theorem bisector_squared (t : Affine.Triangle ℝ P) (σ : Equiv.Perm (Fin 3)) (D : P)
    (hb : Sbtw ℝ (t.points (σ 1)) D (t.points (σ 2)))
    (ha : ∠ (t.points (σ 1)) (t.points (σ 0)) D =
      ∠ D (t.points (σ 0)) (t.points (σ 2))) :
    let X := t.points (σ 0)
    let Y := t.points (σ 1)
    let Z := t.points (σ 2)
    dist X D ^ 2 = dist X Y * dist X Z *
      (1 - (dist Y Z / (dist X Y + dist X Z)) ^ 2) := by
  dsimp only
  let X := t.points (σ 0)
  let Y := t.points (σ 1)
  let Z := t.points (σ 2)
  change dist X D ^ 2 = dist X Y * dist X Z *
    (1 - (dist Y Z / (dist X Y + dist X Z)) ^ 2)
  have hXY : 0 < dist X Y := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 1) (σ.injective (t.independent.injective h))
  have hXZ : 0 < dist X Z := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 2) (σ.injective (t.independent.injective h))
  have hYZ : 0 < dist Y Z := dist_pos.mpr fun h =>
    (by decide : (1 : Fin 3) ≠ 2) (σ.injective (t.independent.injective h))
  have hd := MetaMathlibExt.angle_bisector_theorem_general X Y Z D
    (ordered_independent t σ) hb ha
  have hc : dist Y D * dist X Z = dist X Y * dist D Z :=
    (div_eq_div_iff (dist_ne_zero.mpr hb.ne_right) hXZ.ne').mp hd
  have hs : dist Y D + dist D Z = dist Y Z := hb.wbtw.dist_add_dist
  have hsum : (dist X Y + dist X Z) ≠ 0 := (add_pos hXY hXZ).ne'
  have hu : dist Y D = dist Y Z * dist X Y / (dist X Y + dist X Z) := by
    apply (eq_div_iff hsum).mpr
    linear_combination dist X Y * hs + hc
  have hv : dist D Z = dist Y Z * dist X Z / (dist X Y + dist X Z) := by
    apply (eq_div_iff hsum).mpr
    linear_combination dist X Z * hs - hc
  have hw := dist_sq_mul_dist_add_dist_sq_mul_dist X Y Z D hb.angle₁₂₃_eq_pi
  rw [dist_comm Z D] at hw
  calc
    _ = (dist X Y ^ 2 * dist D Z + dist X Z ^ 2 * dist Y D) / dist Y Z -
        dist Y D * dist D Z := by rw [hw, mul_div_cancel_left₀ _ hYZ.ne', add_sub_cancel_right]
    _ = _ := by rw [hu, hv]; field_simp [hYZ.ne']

/-- The squared length of an internal angle bisector from a vertex of a nondegenerate
Euclidean triangle equals the product of the adjacent side lengths times one minus the
square of the ratio of the opposite side length to the sum of the adjacent side lengths.
Here `D` lies strictly between vertices `1` and `2` and bisects the angle at vertex `0`. -/
public theorem internalAngleBisector_dist_sq (t : Affine.Triangle ℝ P) (D : P)
    (hb : Sbtw ℝ (t.points 1) D (t.points 2))
    (ha : ∠ (t.points 1) (t.points 0) D = ∠ D (t.points 0) (t.points 2)) :
    dist (t.points 0) D ^ 2 = dist (t.points 0) (t.points 1) * dist (t.points 0) (t.points 2) *
      (1 - (dist (t.points 1) (t.points 2) /
        (dist (t.points 0) (t.points 1) + dist (t.points 0) (t.points 2))) ^ 2) :=
  bisector_squared t (Equiv.refl _) D hb ha

private noncomputable def bisectorSq (a b c : ℝ) : ℝ := a * b * (1 - (c / (a + b)) ^ 2)

private theorem bisectorSq_lt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hbc : c < b) (htri : b ≤ a + c) : bisectorSq a c b < bisectorSq a b c := by
  have hab := add_pos ha hb
  have hac := add_pos ha hc
  have hlt : c / (a + b) < b / (a + c) := by
    apply (div_lt_div_iff₀ hab hac).2
    nlinarith [mul_pos ha (sub_pos.mpr hbc), mul_pos (add_pos hb hc) (sub_pos.mpr hbc)]
  have hsmall : 0 ≤ c / (a + b) := div_nonneg hc.le hab.le
  have hlarge : 0 ≤ b / (a + c) := div_nonneg hb.le hac.le
  have hlarge_le : b / (a + c) ≤ 1 := (div_le_one hac).2 htri
  have hfac : 1 - (b / (a + c)) ^ 2 < 1 - (c / (a + b)) ^ 2 :=
    sub_lt_sub_left ((sq_lt_sq₀ hsmall hlarge).2 hlt) _
  have hnonneg : 0 ≤ 1 - (c / (a + b)) ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [one_pow] using (sq_le_sq₀ hsmall zero_le_one).2 (hlt.le.trans hlarge_le)
  unfold bisectorSq
  exact (mul_lt_mul_of_pos_left hfac (mul_pos ha hc)).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbc.le ha.le) hnonneg)

/-- **Steiner–Lehmus theorem.** In a nondegenerate Euclidean triangle, let `D` be the
intersection of the internal bisector at vertex `1` with the opposite side, and let `E` be
the corresponding intersection for vertex `2`. The two bisector lengths are equal if and only
if the opposite side lengths are equal. The interior intersections are expressed by strict
betweenness and the angle equalities specify the two internal bisectors.

Steiner (1844), Aufgabe I, gives an elementary proof that equal bisector lengths force equal
opposite side lengths. -/
public theorem steiner_lehmus (t : Affine.Triangle ℝ P) (D E : P)
    (hD : Sbtw ℝ (t.points 0) D (t.points 2))
    (hDa : ∠ (t.points 0) (t.points 1) D = ∠ D (t.points 1) (t.points 2))
    (hE : Sbtw ℝ (t.points 1) E (t.points 0))
    (hEa : ∠ (t.points 1) (t.points 2) E = ∠ E (t.points 2) (t.points 0)) :
    dist (t.points 1) D = dist (t.points 2) E ↔
      dist (t.points 0) (t.points 1) = dist (t.points 0) (t.points 2) := by
  let A := t.points 0
  let B := t.points 1
  let C := t.points 2
  let a := dist B C
  let b := dist A C
  let c := dist A B
  change dist B D = dist C E ↔ c = b
  have hBD : dist B D ^ 2 = bisectorSq a c b := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have h := bisector_squared t σ D (by simpa [σ, Equiv.swap_apply_def] using hD)
      (by simpa [σ, Equiv.swap_apply_def] using hDa)
    dsimp [σ, Equiv.swap_apply_def] at h
    simpa [bisectorSq, a, b, c, A, B, C, dist_comm (t.points 1) (t.points 0),
      mul_comm, add_comm] using h
  have hCE : dist C E ^ 2 = bisectorSq a b c := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    have h := bisector_squared t σ E (by simpa [σ, Equiv.swap_apply_def] using hE)
      (by simpa [σ, Equiv.swap_apply_def] using hEa)
    dsimp [σ, Equiv.swap_apply_def] at h
    simpa [bisectorSq, a, b, c, A, B, C, dist_comm (t.points 2) (t.points 1),
      dist_comm (t.points 2) (t.points 0), dist_comm (t.points 1) (t.points 0)] using h
  have ha : 0 < a := dist_pos.mpr fun h =>
    (by decide : (1 : Fin 3) ≠ 2) (t.independent.injective h)
  have hb : 0 < b := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 2) (t.independent.injective h)
  have hc : 0 < c := dist_pos.mpr fun h =>
    (by decide : (0 : Fin 3) ≠ 1) (t.independent.injective h)
  have hb_le : b ≤ a + c := by simpa [a, b, c, add_comm] using dist_triangle A B C
  have hc_le : c ≤ a + b := by simpa [a, b, c, dist_comm C B, add_comm] using dist_triangle A C B
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hBD, hCE]
  constructor
  · intro he
    rcases lt_trichotomy c b with h | h | h
    · exact False.elim ((bisectorSq_lt ha hb hc h hb_le).ne he)
    · exact h
    · exact False.elim ((bisectorSq_lt ha hc hb h hc_le).ne he.symm)
  · intro h
    rw [h]

end MathlibExt.Geometry.Euclidean
