/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Independent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.Geometry.Metric
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Between
import Mathlib.Geometry.Euclidean.PerpBisector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squared distance multiplicities of convex polygons (Erdős Problem 94)

For finite sets of points in the Euclidean plane in convex position, the sum of the squares of
unordered-pair distance multiplicities is bounded by a constant times $n^3$, where $n$ is the
number of points. The proof takes the constant to be $3/4$. It uses Cauchy–Schwarz and counts
ordered equal-distance triples by their endpoints. Distinct endpoints have at most two possible
centers on their perpendicular bisector, since no three of the points are collinear.

## References

* T. F. Bloom, *Erdős Problems*, Problem #94, https://www.erdosproblems.com/94.
* Hanno Lefmann and Torsten Thiele, *Point sets with distinct distances*, Combinatorica 15 (1995),
  379–408, Theorem 5.4, https://doi.org/10.1007/BF01299744. We use the counting argument in the
  no-three-collinear case, as exposited by serge at
  https://www.erdosproblems.com/forum/thread/94#post-1956.
-/

open Finset
open scoped EuclideanSpace

namespace MathlibExt.Geometry.ConvexPolygonDistanceEnergyErdosProblem94Wanted

@[expose] public section

/-!
Source: T. F. Bloom, Erdős Problems, Problem #94, https://www.erdosproblems.com/94 (status PROVED
(LEAN)). UnsolvedMath record UM-30006719 (`EP-94`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Convex position as in Problem 93 (`ConvexIndependent ℝ`); the distances and their multiplicities are
MathlibExt's `distanceSet` and `distanceMultiplicity` (unordered pairs, so `∑ f(u_i) = C(n, 2)`); `≪
n³` is one constant `C` for all `n`. Compared with the formal-conjectures statement
`ErdosProblems/94.lean` (`erdos_94`, equivalent; no code imported).
-/

/-- Erdős Problem 94: for `n` points of the plane forming a convex polygon, with distances
`u_1, …, u_t` occurring `f(u_i)` times (unordered pairs; `distanceSet` and `distanceMultiplicity`,
MathlibExt), `∑ f(u_i)² ≪ n³`. -/
def convexPositionDistanceEnergy : Prop :=
  ∃ C : ℝ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
    ConvexIndependent ℝ (fun x : A => (x : EuclideanSpace ℝ (Fin 2))) →
      ∑ u ∈ distanceSet A, (distanceMultiplicity A u : ℝ) ^ 2 ≤ C * (A.card : ℝ) ^ 3

end

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

open Classical in
private noncomputable def neighbors (A : Finset Plane) (x : Plane) (u : ℝ) : Finset Plane :=
  A.filter (fun y ↦ y ≠ x ∧ dist x y = u)

/- Count the ordered pairs of a given distance by their first endpoint. -/
private theorem ordered_card_eq_sum (A : Finset Plane) (u : ℝ) :
    (A.offDiag.filter (fun p ↦ dist p.1 p.2 = u)).card =
      ∑ x ∈ A, (neighbors A x u).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)]
  · apply Finset.sum_congr rfl
    intro x hx
    refine Finset.card_nbij' Prod.snd (fun y ↦ (x, y)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hp
      obtain ⟨⟨⟨_, hb, hab⟩, hd⟩, rfl⟩ := hp
      exact Finset.mem_filter.mpr ⟨hb, hab.symm, hd⟩
    · intro y hy
      obtain ⟨hy, hyx, hd⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hx, hy, hyx.symm⟩, hd⟩, rfl⟩
    · rintro ⟨a, b⟩ hp
      exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
    · intro y _
      rfl
  · intro p hp
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1

open AffineSubspace in
/- A middle point of three distinct points on a bisector lies in the hull of the other two. -/
private theorem card_equidistant_le_two {A : Finset Plane}
    (hA : ConvexIndependent ℝ (fun x : A ↦ (x : Plane)))
    {y z : Plane} (hyz : y ≠ z) :
    (A.filter (fun x ↦ dist x y = dist x z)).card ≤ 2 := by
  classical
  by_contra! hcard
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard
  have hs : ({a, b, c} : Set Plane) ⊆ ↑(perpBisector y z) := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_perpBisector_iff_dist_eq]
    exact ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hc).2⟩
  have hd : Module.finrank ℝ (perpBisector y z).direction = 1 := by
    rw [direction_perpBisector]
    exact Submodule.finrank_orthogonal_span_singleton (n := 1) (vsub_ne_zero.mpr hyz.symm)
  have hcol : Collinear ℝ ({a, b, c} : Set Plane) := by
    apply collinear_iff_finrank_le_one.mpr
    rw [← direction_affineSpan, ← hd]
    exact Submodule.finrank_mono (direction_le (affineSpan_le.mpr hs))
  have hnotBetween {p q r : Plane} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
      (hqp : q ≠ p) (hqr : q ≠ r) (hbetween : Wbtw ℝ p q r) : False := by
    refine (convexIndependent_set_iff_notMem_convexHull_sdiff.mp hA) q hq ?_
    have hsub : ({p, r} : Set Plane) ⊆ (A : Set Plane) \ {q} := by
      simp [Set.insert_subset_iff, hp, hr, hqp.symm, hqr.symm]
    apply convexHull_mono hsub
    rw [convexHull_pair]
    exact hbetween.mem_segment
  have haA := (Finset.mem_filter.mp ha).1
  have hbA := (Finset.mem_filter.mp hb).1
  have hcA := (Finset.mem_filter.mp hc).1
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hnotBetween haA hbA hcA hab.symm hbc h
  · exact hnotBetween hbA hcA haA hbc.symm hac.symm h
  · exact hnotBetween hcA haA hbA hac hab h

/- Count equal-distance triples with fixed center by their common distance. -/
private theorem sum_sq_neighbors (A : Finset Plane) {x : Plane} (hx : x ∈ A) :
    ∑ u ∈ distanceSet A, (neighbors A x u).card ^ 2 =
      ((A ×ˢ A).filter (fun p ↦ p.1 ≠ x ∧ p.2 ≠ x ∧ dist x p.1 = dist x p.2)).card := by
  classical
  let F := (A ×ˢ A).filter (fun p ↦ p.1 ≠ x ∧ p.2 ≠ x ∧ dist x p.1 = dist x p.2)
  have hmaps : (F : Set (Plane × Plane)).MapsTo (fun p ↦ dist x p.1) (distanceSet A) := by
    intro p hp
    obtain ⟨hp, hpx, _, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨(x, p.1), Finset.mem_offDiag.mpr
      ⟨hx, (Finset.mem_product.mp hp).1, hpx.symm⟩, rfl⟩
  change _ = F.card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro u _
  rw [pow_two, ← Finset.card_product]
  congr 1
  ext p
  simp only [F, neighbors, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h₁, hne₁, hd₁⟩, h₂, hne₂, hd₂⟩
    exact ⟨⟨⟨h₁, h₂⟩, hne₁, hne₂, hd₁.trans hd₂.symm⟩, hd₁⟩
  · rintro ⟨⟨⟨h₁, h₂⟩, hne₁, hne₂, hd⟩, hd₁⟩
    exact ⟨⟨h₁, hne₁, hd₁⟩, h₂, hne₂, hd.symm.trans hd₁⟩

/- Regroup the same triples by ordered endpoints, separating repeated endpoints. -/
private theorem sum_sq_neighbors_le {A : Finset Plane}
    (hA : ConvexIndependent ℝ (fun x : A ↦ (x : Plane))) :
    ∑ x ∈ A, ∑ u ∈ distanceSet A, (neighbors A x u).card ^ 2 ≤ 3 * A.card ^ 2 := by
  classical
  let eligible (x : Plane) (p : Plane × Plane) : Prop :=
    p.1 ≠ x ∧ p.2 ≠ x ∧ dist x p.1 = dist x p.2
  calc
    _ = ∑ x ∈ A, ((A ×ˢ A).filter (eligible x)).card :=
      Finset.sum_congr rfl fun _ hx ↦ sum_sq_neighbors A hx
    _ = ∑ p ∈ A ×ˢ A, (A.filter (fun x ↦ eligible x p)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ 3 * A.card ^ 2 := by
      rw [← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag A)]
      calc
        _ ≤ (∑ _ ∈ A.diag, A.card) + ∑ _ ∈ A.offDiag, 2 := by
          apply Nat.add_le_add
          · exact Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
          · apply Finset.sum_le_sum
            intro p hp
            have hle := card_equidistant_le_two hA (Finset.mem_offDiag.mp hp).2.2
            refine (Finset.card_le_card ?_).trans hle
            intro x hx
            obtain ⟨hxA, _, _, hd⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxA, hd⟩
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.diag_card, Finset.offDiag_card, pow_two]
          calc
            _ ≤ A.card * A.card + (A.card * A.card) * 2 :=
              Nat.add_le_add_left (Nat.mul_le_mul_right 2 (Nat.sub_le _ _)) _
            _ = _ := by ring

/--
Resolved true: Lefmann and Thiele proved `∑_i f(u_i)² ≪ n³` for every set of `n` points of the plane
with no three on a line, in particular for points in convex position; erdosproblems.com/94 lists the
problem as proved. Source: T. F. Bloom, Erdős Problems, Problem #94,
https://www.erdosproblems.com/94 (status PROVED (LEAN)); resolution: H. Lefmann and T. Thiele, Point
sets with distinct distances, Combinatorica (1995), 379-408, erdosproblems.com/94: Lefmann and
Thiele prove ∑ f(u_i)² ≪ n³ under the weaker assumption that no three points are on a line,
https://www.erdosproblems.com/94.
-/
public theorem convexPositionDistanceEnergy_holds : convexPositionDistanceEnergy := by
  classical
  refine ⟨3 / 4, fun A hA ↦ ?_⟩
  have hloc (u : ℝ) :
      (distanceMultiplicity A u : ℝ) ^ 2 ≤
        (A.card : ℝ) / 4 * ∑ x ∈ A, ((neighbors A x u).card : ℝ) ^ 2 := by
    have hmul : (distanceMultiplicity A u : ℝ) * 2 ≤
        ∑ x ∈ A, ((neighbors A x u).card : ℝ) := by
      exact_mod_cast show distanceMultiplicity A u * 2 ≤ ∑ x ∈ A, (neighbors A x u).card by
        rw [← ordered_card_eq_sum, distanceMultiplicity]
        exact Nat.div_mul_le_self _ _
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := fun x ↦ ((neighbors A x u).card : ℝ))
    nlinarith only [hsq.trans hcs]
  calc
    _ ≤ ∑ u ∈ distanceSet A,
          (A.card : ℝ) / 4 * ∑ x ∈ A, ((neighbors A x u).card : ℝ) ^ 2 :=
      Finset.sum_le_sum fun u _ ↦ hloc u
    _ = (A.card : ℝ) / 4 * ∑ x ∈ A, ∑ u ∈ distanceSet A, ((neighbors A x u).card : ℝ) ^ 2 := by
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ ≤ (A.card : ℝ) / 4 * (3 * (A.card : ℝ) ^ 2) := by
      have h : ∑ x ∈ A, ∑ u ∈ distanceSet A, ((neighbors A x u).card : ℝ) ^ 2 ≤
          3 * (A.card : ℝ) ^ 2 := by
        exact_mod_cast sum_sq_neighbors_le hA
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end MathlibExt.Geometry.ConvexPolygonDistanceEnergyErdosProblem94Wanted
