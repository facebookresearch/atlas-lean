/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RectilinearSteinerTreeDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : RectilinearSteinerTreeInstance) :
    rectilinearSteinerTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ RectilinearSteinerTreeFeasible i := by
  simp [rectilinearSteinerTreeDec, bitDecode_bitEncode]

/-- A coordinate is its positive part minus its negative part. -/
example : toInt (0, 3) = -3 := by decide

/-- The rectilinear distance adds the coordinate differences. -/
example : rectilinear (1, -2) (-1, 1) = 5 := by decide

/-- A point listed twice is one point of `P`. -/
example : points ([((1, 0), (0, 0)), ((1, 0), (0, 0))], 1) = {(1, 0)} := by decide

/-- A tree on a single vertex has no edge, so its weight is zero. -/
private theorem point_feasible (p : (ℕ × ℕ) × (ℕ × ℕ)) (K : ℕ) :
    RectilinearSteinerTreeFeasible ([p], K) := by
  refine ⟨∅, ⊥, ?_, by simp [totalWeight]⟩
  have hp : (toInt p.1, toInt p.2) ∈ points ([p], K) ∪ ∅ := by simp [points]
  have : Nonempty ↥(points ([p], K) ∪ ∅) := ⟨⟨_, hp⟩⟩
  have hsub : ∀ x y : ↥(points ([p], K) ∪ ∅), x = y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    simp only [points, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.union_empty, Finset.mem_singleton] at hx hy
    exact Subtype.ext (hx.trans hy.symm)
  exact ⟨⟨fun u v => by rw [hsub u v]⟩, SimpleGraph.isAcyclic_bot⟩

/-- One point at the origin, with bound one. -/
private abbrev yes : RectilinearSteinerTreeInstance := ([((0, 0), (0, 0))], 1)

/-- The one-point instance is well formed. -/
private theorem yes_wellFormed : WellFormed yes := by unfold WellFormed; decide

/-- The one-point instance is accepted. -/
example : rectilinearSteinerTreeDec (bitEncode yes) = true := by
  simp [rectilinearSteinerTreeDec, bitDecode_bitEncode, yes_wellFormed, point_feasible]

/-- The weight of an edge is nonnegative. -/
private theorem edgeWeight_nonneg {V : Finset (ℤ × ℤ)} (e : Sym2 V) : 0 ≤ edgeWeight e := by
  induction e using Sym2.ind with
  | _ a b =>
    change 0 ≤ rectilinear a b
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The edges of a walk weigh at least the rectilinear distance between its ends. -/
private theorem walk_weight {V : Finset (ℤ × ℤ)} {T : SimpleGraph V} {x y : V}
    (q : T.Walk x y) : rectilinear x y ≤ (q.edges.map edgeWeight).sum := by
  induction q with
  | nil => simp [rectilinear]
  | @cons u w v h q ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    change rectilinear u v ≤ rectilinear u w + _
    have t1 := abs_sub_le (u : ℤ × ℤ).1 (w : ℤ × ℤ).1 (v : ℤ × ℤ).1
    have t2 := abs_sub_le (u : ℤ × ℤ).2 (w : ℤ × ℤ).2 (v : ℤ × ℤ).2
    unfold rectilinear at ih ⊢
    linarith

/-- The edges of a path weigh at most the whole graph. -/
private theorem path_le_totalWeight {V : Finset (ℤ × ℤ)} {T : SimpleGraph V} {x y : V}
    (q : T.Path x y) : (q.val.edges.map edgeWeight).sum ≤ totalWeight T := by
  classical
  rw [← List.sum_toFinset _ q.property.isTrail.edges_nodup]
  unfold totalWeight
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [List.mem_toFinset] at he
    rw [Set.Finite.mem_toFinset]
    exact q.val.edges_subset_edgeSet he
  · intro e _ _
    exact edgeWeight_nonneg e

/-- The points `(0, 0)` and `(2, 0)`, with bound one. -/
private abbrev no : RectilinearSteinerTreeInstance := ([((0, 0), (0, 0)), ((2, 0), (0, 0))], 1)

/-- The two-point instance is well formed. -/
private theorem no_wellFormed : WellFormed no := by unfold WellFormed; decide

/-- Every tree joining `(0, 0)` and `(2, 0)` weighs at least their distance two. -/
private theorem no_not_feasible : ¬ RectilinearSteinerTreeFeasible no := by
  rintro ⟨Q, T, ht, hw⟩
  have ha : ((0, 0) : ℤ × ℤ) ∈ points no ∪ Q := Finset.mem_union_left _ (by decide)
  have hb : ((2, 0) : ℤ × ℤ) ∈ points no ∪ Q := Finset.mem_union_left _ (by decide)
  obtain ⟨p⟩ := ht.1.preconnected ⟨_, ha⟩ ⟨_, hb⟩
  have h1 := walk_weight p.toPath.val
  have h2 := path_le_totalWeight p.toPath
  have hK : totalWeight T ≤ 1 := by exact_mod_cast hw
  have hd : rectilinear (0, 0) (2, 0) = 2 := by decide
  change rectilinear (0, 0) (2, 0) ≤ _ at h1
  omega

/-- The two-point instance is rejected although it is well formed. -/
example : rectilinearSteinerTreeDec (bitEncode no) = false := by
  simp [rectilinearSteinerTreeDec, bitDecode_bitEncode, no_not_feasible]

/-- The bound zero is malformed, although a single point is feasible for it. -/
example : RectilinearSteinerTreeFeasible ([((0, 0), (0, 0))], 0) ∧
    ¬ WellFormed ([((0, 0), (0, 0))], 0) :=
  ⟨point_feasible _ _, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : rectilinearSteinerTreeDec [true] = false := by
  have h : bitDecode (α := RectilinearSteinerTreeInstance) [true] = none := rfl
  simp [rectilinearSteinerTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
