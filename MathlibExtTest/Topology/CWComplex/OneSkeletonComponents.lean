/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.CWComplex.OneSkeletonComponents
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Tests for the path components of a one-skeleton
-/

open Topology Metric Set
open Topology.CWComplex.OneSkeletonGraph

noncomputable section

namespace MathlibExtTest.OneSkeletonComponents

private abbrev V := Fin 1 → ℝ
private abbrev C := closedBall (0 : V) 1
private def tip : Bool → V | false => -1 | true => 1
private theorem tips {a b : Bool} : tip a = tip b → a = b := by
  intro h; cases a <;> cases b <;> try rfl
  all_goals have e := congrFun h 0; norm_num [tip] at e

private def labels : ℕ → Type | 0 => Bool | 1 => Unit | _ + 2 => Empty
private def chart : (n : ℕ) → labels n → PartialEquiv (Fin n → ℝ) V
  | 0, b => PartialEquiv.single ![] (tip b)
  | 1, _ => PartialEquiv.ofSet (ball 0 1)
  | _ + 2, h => h.elim

private theorem tip_norm (b : Bool) : ‖tip b‖ = 1 := by cases b <;> simp [tip]
private theorem tip_out (b : Bool) : tip b ∉ ball 0 1 := by simp [tip_norm]
private theorem tip_in (b : Bool) : tip b ∈ C := by simp [tip_norm]

-- A real edge, not just an abstract hypothesis of adjacency: two distinct vertices and
-- the identity characteristic map on their interval.
private instance intervalCW : CWComplex C where
  cell := labels
  map := chart
  source_eq := by
    rintro (_ | _ | n) j
    · ext x; simp [chart, Matrix.empty_eq, PartialEquiv.single]
    · rfl
    · exact j.elim
  continuousOn := by
    rintro (_ | _ | n) j
    · exact continuous_const.continuousOn
    · exact continuous_id.continuousOn
    · exact j.elim
  continuousOn_symm := by
    rintro (_ | _ | n) j
    · exact continuous_const.continuousOn
    · exact continuous_id.continuousOn
    · exact j.elim
  pairwiseDisjoint' := by
    rintro ⟨(_ | _ | n), i⟩ _ ⟨(_ | _ | m), j⟩ _ hn
    all_goals try first | exact i.elim | exact j.elim
    · apply disjoint_left.mpr; rintro x ⟨_, _, rfl⟩ ⟨_, _, he⟩
      exact hn (congrArg (Sigma.mk 0) (tips he.symm))
    · apply disjoint_left.mpr; rintro x ⟨_, _, rfl⟩ ⟨z, hz, rfl⟩; exact tip_out i hz
    · apply disjoint_left.mpr; rintro x ⟨z, hz, rfl⟩ ⟨_, _, he⟩
      change tip j = z at he; exact tip_out j (he ▸ hz)
    · exact (hn (congrArg (Sigma.mk 1) (Subsingleton.elim (α := Unit) i j))).elim
  mapsTo' := by
    rintro (_ | _ | n) j
    · exact ⟨fun _ ↦ ∅, fun x hx ↦ by
        rw [sphere_eq_empty_of_subsingleton one_ne_zero] at hx; exact hx.elim⟩
    · classical
      refine ⟨fun m ↦ if h : m = 0 then h ▸ (Finset.univ : Finset Bool) else ∅, ?_⟩
      intro x hx
      have hnorm : |x 0| = 1 := by
        simpa [mem_sphere_zero_iff_norm, Pi.norm_def, Real.norm_eq_abs] using hx
      rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with h | h
      all_goals simp only [mem_iUnion, exists_prop]; refine ⟨0, by decide, ?_⟩
      · exact ⟨true, show true ∈ (Finset.univ : Finset Bool) from Finset.mem_univ _, ![], by simp,
          funext fun a ↦ by
            change 1 = x a; simpa [Fin.eq_zero a] using h.symm⟩
      · exact ⟨false, show false ∈ (Finset.univ : Finset Bool) from Finset.mem_univ _, ![], by simp,
          funext fun a ↦ by
            change -1 = x a; simpa [Fin.eq_zero a] using h.symm⟩
    · exact j.elim
  closed' := by
    intro T hT ht; have hc := ht 1 (); change IsClosed (T ∩ id '' C) at hc
    rwa [image_id, inter_eq_left.mpr hT] at hc
  union' := by
    refine subset_antisymm (iUnion₂_subset ?_) ?_
    · rintro (_ | _ | n) j
      · rintro _ ⟨_, _, rfl⟩; exact tip_in j
      · change id '' C ⊆ C; rw [image_id]
      · exact j.elim
    · exact subset_iUnion₂_of_subset 1 () (by change C ⊆ id '' C; rw [image_id])

private def v (b : Bool) : (CWComplex.OneSkeletonGraph C).vertexSet := ⟨b, trivial⟩

-- The negative and positive endpoints are different vertices but define the same component
-- of the carrier. Conversely any two points in a discrete three-vertex complex have the
-- same component only if they were the same vertex.
example : v false ≠ v true ∧
    (CWComplex.OneSkeletonGraph C).toSimpleGraph.Reachable (v false) (v true) ∧
    ZerothHomotopy.mk (vertexPoint C (v false).val) =
      ZerothHomotopy.mk (vertexPoint C (v true).val) := by
  have hp := (convex_closedBall (0 : V) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩
  have hj : Joined (vertexPoint C (v false).val) (vertexPoint C (v true).val) :=
    (hp.joinedIn _ (vertexPoint C (v false).val).2 _ (vertexPoint C (v true).val).2).joined_subtype
  have ne (h : v false = v true) : False :=
    Bool.noConfusion (show false = true from
      congrArg (fun w : (CWComplex.OneSkeletonGraph C).vertexSet ↦ (w.val : Bool)) h)
  exact ⟨ne,
    (joined_iff_reachable C _ _).mp hj, Quotient.sound hj⟩

example (a b : (CWComplex.OneSkeletonGraph (univ : Set (Fin 3))).vertexSet) :
    (CWComplex.OneSkeletonGraph (univ : Set (Fin 3))).toSimpleGraph.Reachable a b ↔ a = b := by
  rw [← joined_iff_reachable]; constructor
  · rintro ⟨p⟩
    have h := (isPreconnected_range p.continuous).subsingleton
      (Set.mem_range_self (f := ⇑p) 0) (Set.mem_range_self (f := ⇑p) 1)
    have e := p.source.symm.trans (h.trans p.target)
    have he := congrArg (fun z : (univ : Set (Fin 3)) ↦ z.val) e
    simp only [vertexPoint_val] at he
    exact Subtype.ext (CWComplex.injective_map_zero _ he)
  · rintro rfl; exact .refl _

-- If two points in the one-skeleton can be joined through a higher cell, the inclusion
-- theorem gives a path lying in the one-skeleton, even with noninjective attaching maps.
example {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) [CWComplex K]
    {x y : (CWComplex.skeleton K 1 : Set X)} {n : ℕ} (j : RelCWComplex.cell K (n + 2))
    (hx : x.val ∈ CWComplex.closedCell (n + 2) j) (hy : y.val ∈ CWComplex.closedCell (n + 2) j) :
    Joined x y := by
  have path := ((convex_closedBall (0 : Fin (n + 2) → ℝ) 1).isPathConnected
    ⟨0, mem_closedBall_self zero_le_one⟩).image' (RelCWComplex.continuousOn (n + 2) j)
  have h := ((path.joinedIn _ hx _ hy).mono (CWComplex.closedCell_subset_complex _ j)).joined_subtype
  apply Quotient.exact (a := x) (b := y) (s := pathSetoid (CWComplex.skeleton K 1 : Set X))
  exact (bijective_oneSkeleton_components K).injective (Quotient.sound h)

end MathlibExtTest.OneSkeletonComponents
