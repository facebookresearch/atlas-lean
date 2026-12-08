/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- **Conway circle theorem.** Let $A$, $B$, $C$ be affinely independent points of the Euclidean
plane, and write $a = d(B, C)$, $b = d(A, C)$, $c = d(A, B)$ for the side lengths, where $d$ is
the Euclidean distance. Extend each side beyond each of its endpoints by the length of the side
opposite that endpoint; this gives the six points

$$A + \tfrac{a}{c}(A - B),\quad B + \tfrac{b}{c}(B - A),\quad B + \tfrac{b}{a}(B - C),$$

$$C + \tfrac{c}{a}(C - B),\quad C + \tfrac{c}{b}(C - A),\quad A + \tfrac{a}{b}(A - C).$$

Then there are a point $O$ and a real number $r$ such that all six points are at distance $r$
from $O$.

Proves `Wanted` entry `conway_circle_theorem` (statement `conway-circle-s1`).

Source: https://en.wikipedia.org/wiki/Conway_circle_theorem
-/
theorem conway_circle_theorem (A B C : EuclideanSpace ℝ (Fin 2))
    (hABC : AffineIndependent ℝ (![A, B, C] : Fin 3 → EuclideanSpace ℝ (Fin 2))) :
    ∃ (O : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      A + (dist B C / dist A B) • (A - B) ∈ Metric.sphere O r ∧
      B + (dist A C / dist A B) • (B - A) ∈ Metric.sphere O r ∧
      B + (dist A C / dist B C) • (B - C) ∈ Metric.sphere O r ∧
      C + (dist A B / dist B C) • (C - B) ∈ Metric.sphere O r ∧
      C + (dist A B / dist A C) • (C - A) ∈ Metric.sphere O r ∧
      A + (dist B C / dist A C) • (A - C) ∈ Metric.sphere O r := by
  -- The triangle is nondegenerate, so vertices are pairwise distinct.
  have hinj := hABC.injective
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hAB : A ≠ B := fun h => h01 (hinj (by simpa using h))
  have hAC : A ≠ C := fun h => h02 (hinj (by simpa using h))
  have hBC : B ≠ C := fun h => h12 (hinj (by simpa using h))
  -- Side lengths: a opposite A, b opposite B, c opposite C.
  set a := dist B C with ha
  set b := dist A C with hb
  set c := dist A B with hc
  have ha0 : 0 < a := by rw [ha]; exact dist_pos.mpr hBC
  have hb0 : 0 < b := by rw [hb]; exact dist_pos.mpr hAC
  have hc0 : 0 < c := by rw [hc]; exact dist_pos.mpr hAB
  have ha0' : a ≠ 0 := ne_of_gt ha0
  have hb0' : b ≠ 0 := ne_of_gt hb0
  have hc0' : c ≠ 0 := ne_of_gt hc0
  set p := a + b + c with hp
  have hp0 : 0 < p := by rw [hp]; exact add_pos (add_pos ha0 hb0) hc0
  have hp0' : p ≠ 0 := ne_of_gt hp0
  have habc : a + b + c ≠ 0 := ne_of_gt (add_pos (add_pos ha0 hb0) hc0)
  -- The center is the incenter, as a barycentric combination.
  set O : EuclideanSpace ℝ (Fin 2) := p⁻¹ • (a • A + b • B + c • C) with hO
  -- Norms of the edge vectors.
  have e1n : ‖B - A‖ = c := by rw [hc, ← dist_eq_norm]; exact dist_comm _ _
  have e2n : ‖C - A‖ = b := by rw [hb, ← dist_eq_norm]; exact dist_comm _ _
  have haN : ‖B - C‖ = a := by rw [ha, ← dist_eq_norm]
  have h11 : ‖B - A‖ ^ 2 = c ^ 2 := by rw [e1n]
  have h22 : ‖C - A‖ ^ 2 = b ^ 2 := by rw [e2n]
  -- Inner product of the edge vectors (law of cosines).
  set g := inner ℝ (B - A) (C - A) with hgdef
  have hcomm2 : inner ℝ (C - A) (B - A) = g := by
    rw [hgdef]; exact real_inner_comm _ _
  have hg : g = (b ^ 2 + c ^ 2 - a ^ 2) / 2 := by
    have h := norm_sub_sq_real (B - A) (C - A)
    have he : (B - A) - (C - A) = B - C := by abel
    rw [he, haN, e1n, e2n, ← hgdef] at h
    linarith
  -- Squared norm of a combination of the edge vectors.
  have key : ∀ α β : ℝ, ‖α • (B - A) + β • (C - A)‖ ^ 2
      = α ^ 2 * c ^ 2 + 2 * α * β * g + β ^ 2 * b ^ 2 := by
    intro α β
    conv_lhs => rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, h11, h22, ← hgdef, hcomm2]
    ring
  -- The center relative to A, in the basis of edge vectors.
  have eOA : O - A = (b / p) • (B - A) + (c / p) • (C - A) := by
    rw [hO]
    match_scalars <;> field_simp
    linarith
  -- A point with coordinates `(x, y)` relative to `A` lies on the circle through the first
  -- point as soon as the squared norms of their displacements from `O` agree.
  have mem_sphere_of_quadratic_eq : ∀ (X : EuclideanSpace ℝ (Fin 2)) (x y : ℝ),
      X - A = x • (B - A) + y • (C - A) →
      (x - b / p) ^ 2 * c ^ 2 + 2 * (x - b / p) * (y - c / p) * g + (y - c / p) ^ 2 * b ^ 2
        = (-(a / c) - b / p) ^ 2 * c ^ 2 + 2 * (-(a / c) - b / p) * (0 - c / p) * g
          + (0 - c / p) ^ 2 * b ^ 2 →
      X ∈ Metric.sphere O (dist (A + (a / c) • (A - B)) O) := by
    have hdist : ∀ (X : EuclideanSpace ℝ (Fin 2)) (x y : ℝ),
        X - A = x • (B - A) + y • (C - A) →
        dist X O ^ 2 = (x - b / p) ^ 2 * c ^ 2 + 2 * (x - b / p) * (y - c / p) * g
          + (y - c / p) ^ 2 * b ^ 2 := by
      intro X x y h
      rw [dist_eq_norm, ← key, show X - O = (X - A) - (O - A) by abel, h, eOA]
      congr 2
      module
    intro X x y h hq
    rw [Metric.mem_sphere]
    apply (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp
    rw [hdist X x y h, hdist _ (-(a / c)) 0 (by module), hq]
  -- All six points share the first point's distance from O; what remains for each is an
  -- identity of rational functions in the side lengths.
  refine ⟨O, dist (A + (a / c) • (A - B)) O, Metric.mem_sphere.mpr rfl,
    mem_sphere_of_quadratic_eq _ (1 + b / c) 0 (by module) ?_,
    mem_sphere_of_quadratic_eq _ (1 + b / a) (-(b / a)) (by module) ?_,
    mem_sphere_of_quadratic_eq _ (-(c / a)) (1 + c / a) (by module) ?_,
    mem_sphere_of_quadratic_eq _ 0 (1 + c / b) (by module) ?_,
    mem_sphere_of_quadratic_eq _ 0 (-(a / b)) (by module) ?_⟩
  all_goals rw [hg, hp]; field_simp; ring

end MetaMathlibExt
