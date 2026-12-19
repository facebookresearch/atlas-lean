/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith

/-!
# Making compact sets meet under bounded Hausdorff perturbations

A prescribed meeting point can be added to each set, without moving any of its original points.
For two sets in a real normed space, splitting the segment joining a nearest pair gives the
sharp tradeoff between the two allowed perturbations.
-/

public section

open Set TopologicalSpace

namespace Metric

variable {X : Type*} [MetricSpace X]

private lemma point_cost_le {A B : TopologicalSpace.NonemptyCompacts X} {z : X} (hz : z ∈ B) :
    infDist z A ≤ dist A B := by
  rw [dist_comm A B, TopologicalSpace.NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hz (hausdorffEDist_ne_top_of_nonempty_of_bounded
    B.nonempty A.nonempty B.isCompact.isBounded A.isCompact.isBounded)

private noncomputable def withPoint (A : TopologicalSpace.NonemptyCompacts X) (z : X) :
    TopologicalSpace.NonemptyCompacts X := ⟨⟨insert z (A : Set X), A.isCompact.insert z⟩,
      insert_nonempty ..⟩

private lemma dist_withPoint (A : TopologicalSpace.NonemptyCompacts X) (z : X) :
    dist A (withPoint A z) = infDist z A := by
  refine le_antisymm ?_ (point_cost_le (mem_insert z (A : Set X)))
  rw [TopologicalSpace.NonemptyCompacts.dist_eq]
  apply hausdorffDist_le_of_infDist infDist_nonneg
  · intro x hx
    exact (infDist_zero_of_mem (mem_insert_of_mem z hx)).trans_le infDist_nonneg
  · rintro x (rfl | hx)
    · exact le_rfl
    · exact (infDist_zero_of_mem hx).trans_le infDist_nonneg

/-- **Hausdorff budgets for making a family of compact sets contain a prescribed point.**
Let $A_i$ be nonempty compact sets in a metric space, $r_i$ real budgets, and $z$ an ambient
point. There are nonempty compact $B_i$ all containing $z$ and satisfying
$d_H(A_i,B_i)\le r_i$ exactly when $d(z,A_i)\le r_i$ for every $i$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.10(c), p. 294,
https://www.jirka.org/ra/, asks for a nearest pair between compact sets, not a criterion for
perturbing the sets. -/
theorem exists_compact_perturbations_containing_iff {ι : Type*}
    (A : ι → TopologicalSpace.NonemptyCompacts X) (r : ι → ℝ) (z : X) :
    (∃ B : ι → TopologicalSpace.NonemptyCompacts X, ∀ i, z ∈ B i ∧ dist (A i) (B i) ≤ r i) ↔
      ∀ i, infDist z (A i) ≤ r i := by
  constructor
  · rintro ⟨B, h⟩ i
    exact (point_cost_le (h i).1).trans (h i).2
  · intro h
    exact ⟨fun i ↦ withPoint (A i) z, fun i ↦ ⟨mem_insert .., (dist_withPoint _ z).trans_le (h i)⟩⟩

private abbrev distances (A B : TopologicalSpace.NonemptyCompacts X) : Set ℝ :=
  (fun p : X × X ↦ dist p.1 p.2) '' ((A : Set X) ×ˢ (B : Set X))

private theorem nearest (A B : TopologicalSpace.NonemptyCompacts X) :
    IsLeast (distances A B) (sInf (distances A B)) := by
  obtain ⟨v, hv⟩ := ((A.isCompact.prod B.isCompact).image continuous_dist).exists_isLeast
    ((A.nonempty.prod B.nonempty).image _)
  exact hv.csInf_eq.symm ▸ hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Two compact sets can meet exactly when their Hausdorff budgets cover the gap.**
For nonempty compact sets $A,B$ in a real normed space, let $g$ be the infimum of their
pairwise distances. For $r,s\ge0$, intersecting nonempty compact sets $A',B'$ with
$d_H(A,A')\le r$ and $d_H(B,B')\le s$ exist if and only if $g\le r+s$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.10(c), p. 294,
https://www.jirka.org/ra/, asks to attain the distance between nonempty compact sets. The
criterion for intersection after perturbation is additional. -/
theorem exists_intersecting_compact_perturbations_iff (A B : TopologicalSpace.NonemptyCompacts E)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∃ A' B' : TopologicalSpace.NonemptyCompacts E, dist A A' ≤ r ∧ dist B B' ≤ s ∧
      ((A' : Set E) ∩ (B' : Set E)).Nonempty) ↔
      sInf ((fun p : E × E ↦ dist p.1 p.2) '' ((A : Set E) ×ˢ (B : Set E))) ≤ r + s := by
  have hmin := nearest A B
  constructor
  · rintro ⟨A', B', ha, hb, z, hza, hzb⟩
    obtain ⟨a, hA, haz⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty z
    obtain ⟨b, hB, hbz⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty z
    have h₁ := (point_cost_le hza).trans ha
    have h₂ := (point_cost_le hzb).trans hb
    have h₃ := hmin.2 (mem_image_of_mem _ (mk_mem_prod hA hB))
    exact h₃.trans ((dist_triangle a z b).trans (add_le_add
      ((dist_comm a z).trans_le (haz ▸ h₁)) (hbz ▸ h₂)))
  · intro h
    obtain ⟨⟨a,b⟩, ⟨hA, hB⟩, he⟩ := hmin.1
    obtain ⟨z, hza, hzb⟩ := exists_dist_le_le hr hs (show dist a b ≤ s + r by
      rw [add_comm s, show dist a b = _ from he]; exact h)
    exact ⟨withPoint A z, withPoint B z,
      (dist_withPoint _ _).trans_le ((infDist_le_dist_of_mem hA).trans
        ((dist_comm z a).trans_le hza)),
      (dist_withPoint _ _).trans_le ((infDist_le_dist_of_mem hB).trans hzb),
      ⟨z, mem_insert .., mem_insert ..⟩⟩

/-- **Least Hausdorff displacement of a compact pair needed for intersection.**
For nonempty compact $A,B$ in a real normed space, measure displacement of the pair by the
maximum of the two Hausdorff distances. Among intersecting compact pairs, the least such
displacement from $(A,B)$ is half the infimum of the distances from a point of $A$ to a point
of $B$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.10(c), p. 294,
https://www.jirka.org/ra/, concerns closest points without perturbation, not the minimum
Hausdorff displacement of the pair. -/
theorem isLeast_dist_to_intersecting_compact_pairs (A B : TopologicalSpace.NonemptyCompacts E) :
    IsLeast ((fun p : TopologicalSpace.NonemptyCompacts E × TopologicalSpace.NonemptyCompacts E ↦
      dist (A, B) p) '' {p | ((p.1 : Set E) ∩ (p.2 : Set E)).Nonempty})
      (sInf ((fun p : E × E ↦ dist p.1 p.2) '' ((A : Set E) ×ˢ (B : Set E))) / 2) := by
  let g := sInf (distances A B)
  have hg : 0 ≤ g := by
    obtain ⟨p, _, he⟩ := (nearest A B).1
    exact (dist_nonneg (x := p.1) (y := p.2)).trans_eq he
  have hhalf : 0 ≤ g / 2 := by positivity
  have hz := (exists_intersecting_compact_perturbations_iff A B hhalf hhalf).2
    (show g ≤ g / 2 + g / 2 by linarith)
  have lower (p : TopologicalSpace.NonemptyCompacts E × TopologicalSpace.NonemptyCompacts E)
      (h : ((p.1 : Set E) ∩ (p.2 : Set E)).Nonempty) : g / 2 ≤ dist (A, B) p := by
    let R := dist (A, B) p
    have hR : 0 ≤ R := dist_nonneg
    have hsum := (exists_intersecting_compact_perturbations_iff A B hR hR).1
      ⟨p.1, p.2, le_max_left .., le_max_right .., h⟩
    change g ≤ R + R at hsum
    change g / 2 ≤ R
    linarith
  refine ⟨?_, fun _ ⟨p, hp, he⟩ ↦ he ▸ lower p hp⟩
  obtain ⟨A', B', ha, hb, hi⟩ := hz
  exact ⟨(A', B'), hi, (max_le ha hb).antisymm (lower (A', B') hi)⟩

end Metric
