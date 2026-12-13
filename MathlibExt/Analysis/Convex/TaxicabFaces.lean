/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The taxicab balls and their supporting faces

The closed unit ball for the sum norm is the convex hull of the signed coordinate vectors,
whereas the open unit ball is the interior of that hull. A linear functional selects the
hull of exactly the signed vertices where its coefficient is maximal in absolute value and
the sign agrees. The proof separates a fact about arbitrary convex hulls from the coordinate
geometry of this particular ball.
-/

public section

open Set Metric

namespace TaxicabFaces

/-- **Maximizers of a linear functional on a convex hull.**
Let $S$ be any subset of a real normed space and $L$ a continuous real linear functional.
The set of maximizers of $L$ on the convex hull of $S$ is the convex hull of its maximizers
on $S$. This uses the ordinary convex hull (finite combinations), not its closure. No
compactness or existence of a maximizer is assumed.

Source: proved here. -/
theorem exposed_hull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (L : E →L[ℝ] ℝ) :
    L.toExposed (convexHull ℝ S) = convexHull ℝ (L.toExposed S) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hm⟩
    obtain ⟨J, _, w, z, hw, hsum, hz, hx'⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hle (j : J) := hm (z j) (subset_convexHull ℝ S (hz j))
    have he : (∑ j, w j * L (z j)) = ∑ j, w j * L x := by
      rw [← Finset.sum_mul, hsum, one_mul, ← hx', map_sum]; simp [map_smul]
    have ht := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j))).mp he
    let A := Finset.univ.filter (fun j => w j ≠ 0)
    have hz' (j : J) (hj : j ∈ A) : z j ∈ L.toExposed S := by
      have h := mul_left_cancel₀ (Finset.mem_filter.mp hj).2 (ht j (Finset.mem_univ _))
      exact ⟨hz j, fun y hy => h ▸ hm y (subset_convexHull ℝ S hy)⟩
    have hA : ∑ j ∈ A, w j = 1 := by simpa [A, Finset.sum_filter_ne_zero] using hsum
    have hZ : ∑ j ∈ A, w j • z j = x := by
      rw [← hx']; apply Finset.sum_filter_of_ne; intro i _ hi hw0; simp [hw0] at hi
    rw [← hZ]; exact (convex_convexHull ..).sum_mem (fun j _ => hw j) hA
      (fun j hj => subset_convexHull ℝ _ (hz' j hj))
  · apply convexHull_min _
      (ContinuousLinearMap.toExposed.isExposed.convex (convex_convexHull ℝ S))
    rintro x ⟨hx, hm⟩; refine ⟨subset_convexHull ℝ _ hx, ?_⟩; intro y hy
    obtain ⟨z, hz, h⟩ := (L.toLinearMap.convexOn (convex_univ : Convex ℝ (univ : Set E)))
      |>.exists_ge_of_mem_convexHull (subset_univ S) hy
    exact h.trans (hm z hz)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local notation "X" => PiLp 1 (fun _ : ι => ℝ)
local notation "V" => (Set.ofPred (fun x : X => ∃ i : ι,
  x = PiLp.single 1 i 1 ∨ x = PiLp.single 1 i (-1)))

/-- **The open and closed unit balls in the taxicab norm.**
For a nonempty finite set of real coordinates let $V=\{\pm e_i\}$ be the signed unit vectors.
In the norm $\|x\|_1=\sum_i |x_i|$, the closed unit ball centered at zero equals the convex
hull of $V$, and the open unit ball equals the interior of that convex hull.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.4(b), p. 31, asks for the unit ball of the sum norm and suggests a finite convex hull.
Here the hull describes the closed ball; the open ball is its interior. -/
theorem balls : closedBall (0 : X) 1 = convexHull ℝ V ∧
    ball (0 : X) 1 = interior (convexHull ℝ V) := by
  have hin : V ⊆ closedBall (0 : X) 1 := by
    rintro _ ⟨i, rfl | rfl⟩ <;> simp [PiLp.norm_single]
  have he : closedBall (0 : X) 1 = convexHull ℝ V := by
    apply Subset.antisymm _ (convexHull_min hin (convex_closedBall _ _))
    rw [← convexHull_sphere_eq_closedBall (0 : X) 1]; apply convexHull_min _ (convex_convexHull ..)
    intro x hx; let s (i : ι) := if 0 ≤ x i then (1 : ℝ) else -1
    have hs (i) : |x i| * s i = x i := by
      dsimp [s]; split_ifs with h
      · rw [abs_of_nonneg h, mul_one]
      · rw [abs_of_neg (lt_of_not_ge h), mul_neg_one, neg_neg]
    refine mem_convexHull_of_exists_fintype (fun i => |x i|) (fun i => PiLp.single 1 i (s i))
      (fun _ => abs_nonneg _) ?_ ?_ ?_
    · simpa only [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L1, Real.norm_eq_abs] using hx
    · intro i; refine ⟨i, ?_⟩; dsimp [s]; split_ifs <;> simp
    · ext j
      simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, mul_ite, smul_eq_mul, hs]
  exact ⟨he, by rw [← he, interior_closedBall _ one_ne_zero]⟩

/-- **Supporting faces of the taxicab ball from signed extremal coordinates.**
On a nonempty finite real coordinate space with the sum norm, let $L$ be a real linear
functional and write $a_j=L(e_j)$. Its maximizers on the closed unit ball form the convex
hull of the vectors $s e_i$, $s\in\{-1,1\}$, for which $|a_j|\le s a_i$ for every $j$.
The zero functional selects all signed vertices.

Source: proved here. -/
theorem support_face (L : X →L[ℝ] ℝ) : L.toExposed (closedBall (0 : X) 1) =
    convexHull ℝ {x : X | ∃ (i : ι) (s : ℝ), (s = 1 ∨ s = -1) ∧ x = PiLp.single 1 i s ∧
      ∀ j, |L (PiLp.single 1 j 1)| ≤ s * L (PiLp.single 1 i 1)} := by
  rw [(balls (ι := ι)).1, exposed_hull]; congr 1; ext x
  constructor
  · rintro ⟨⟨i, h | h⟩, hm⟩
    · refine ⟨i, 1, Or.inl rfl, h, fun j => ?_⟩; rw [one_mul, ← h, abs_le']
      exact ⟨hm _ ⟨j, Or.inl rfl⟩, by simpa [PiLp.single_neg] using hm _ ⟨j, Or.inr rfl⟩⟩
    · refine ⟨i, -1, Or.inr rfl, h, fun j => ?_⟩
      have he : L x = -L (PiLp.single 1 i 1) := by rw [h, PiLp.single_neg, map_neg]
      rw [neg_one_mul, ← he, abs_le']
      exact ⟨hm _ ⟨j, Or.inl rfl⟩, by simpa [PiLp.single_neg] using hm _ ⟨j, Or.inr rfl⟩⟩
  · rintro ⟨i, s, rfl | rfl, rfl, h⟩
    · refine ⟨⟨i, Or.inl rfl⟩, ?_⟩; rintro _ ⟨j, rfl | rfl⟩
      · simpa using (le_abs_self _).trans (h j)
      · simpa [PiLp.single_neg] using (neg_le_abs _).trans (h j)
    · refine ⟨⟨i, Or.inr rfl⟩, ?_⟩; rintro _ ⟨j, rfl | rfl⟩
      · simpa [PiLp.single_neg] using (le_abs_self _).trans (h j)
      · simpa [PiLp.single_neg] using (neg_le_abs _).trans (h j)

end TaxicabFaces
