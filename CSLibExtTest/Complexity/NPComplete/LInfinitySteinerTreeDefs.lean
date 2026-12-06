/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LInfinitySteinerTreeDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree

open RectilinearSteinerTree (RectilinearSteinerTreeInstance points toInt)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The single point `(0, 0)` with bound `B`. -/
private abbrev single (B : ℕ) : RectilinearSteinerTreeInstance := ([((0, 0), (0, 0))], B)

/-- The points `(0, 0)` and `(2, 0)` with bound `1`. -/
private abbrev far : RectilinearSteinerTreeInstance := ([((0, 0), (0, 0)), ((2, 0), (0, 0))], 1)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : RectilinearSteinerTreeInstance) :
    lInfinitySteinerTreeDec (bitEncode i) = true ↔
      RectilinearSteinerTree.WellFormed i ∧ LInfinitySteinerTreeFeasible i := by
  simp [lInfinitySteinerTreeDec, bitDecode_bitEncode]

/-- A point is a difference of two naturals, and the distance is the larger coordinate gap:
the diagonal neighbour `(1, 1)` of the origin is at distance `1`, not `2`. -/
example : points far = {(0, 0), (2, 0)} ∧ chebyshev (0, 0) (1, 1) = 1 := by
  refine ⟨by decide, by decide⟩

/-- One point needs no edge: the one-vertex tree weighs `0`. -/
private theorem single_feasible (B : ℕ) : LInfinitySteinerTreeFeasible (single B) := by
  have hmem : ((0, 0) : ℤ × ℤ) ∈ points (single B) ∪ ∅ := by simp [points, toInt]
  have hv : ∀ x : ↥(points (single B) ∪ ∅), x = ⟨(0, 0), hmem⟩ := by
    rintro ⟨x, hx⟩
    simp [points, toInt] at hx
    subst hx
    rfl
  have : Nonempty ↥(points (single B) ∪ ∅) := ⟨⟨(0, 0), hmem⟩⟩
  refine ⟨∅, ⊥, ⟨⟨fun u v => by rw [hv u, hv v]⟩, SimpleGraph.isAcyclic_bot⟩, ?_⟩
  simp [totalWeight]

/-- The decision problem accepts the single point with bound `1`. -/
example : lInfinitySteinerTreeDec (bitEncode (single 1)) = true := by
  have hw : RectilinearSteinerTree.WellFormed (single 1) := by
    unfold RectilinearSteinerTree.WellFormed; decide
  simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw, single_feasible]

/-- The distance satisfies the triangle inequality. -/
private theorem chebyshev_triangle (a b c : ℤ × ℤ) :
    chebyshev a c ≤ chebyshev a b + chebyshev b c := by
  unfold chebyshev
  have h1 := abs_sub_le a.1 b.1 c.1
  have h2 := abs_sub_le a.2 b.2 c.2
  refine max_le ?_ ?_
  · linarith [le_max_left |a.1 - b.1| |a.2 - b.2|, le_max_left |b.1 - c.1| |b.2 - c.2|]
  · linarith [le_max_right |a.1 - b.1| |a.2 - b.2|, le_max_right |b.1 - c.1| |b.2 - c.2|]

/-- Every edge has nonnegative weight. -/
private theorem edgeWeight_nonneg {V : Finset (ℤ × ℤ)} (e : Sym2 V) : 0 ≤ edgeWeight e := by
  induction e using Sym2.ind with
  | _ a b => exact le_max_of_le_left (abs_nonneg _)

/-- A walk weighs at least the distance between its ends. -/
private theorem walk_bound {V : Finset (ℤ × ℤ)} {T : SimpleGraph V} {u w : V} (p : T.Walk u w) :
    chebyshev u w ≤ (p.edges.map edgeWeight).sum := by
  induction p with
  | nil => simp [chebyshev]
  | @cons x y z _ _ ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have hxy : edgeWeight s(x, y) = chebyshev x y := rfl
    linarith [chebyshev_triangle x y z]

/-- A tree joining points at distance `2` weighs at least `2`, above the bound `1`. -/
private theorem far_infeasible : ¬ LInfinitySteinerTreeFeasible far := by
  rintro ⟨Q, T, hT, hW⟩
  let a : ↥(points far ∪ Q) := ⟨(0, 0), Finset.mem_union_left _ (by simp [points, toInt])⟩
  let b : ↥(points far ∪ Q) := ⟨(2, 0), Finset.mem_union_left _ (by simp [points, toInt])⟩
  obtain ⟨p⟩ := hT.connected.preconnected a b
  let q := p.toPath
  have h1 := walk_bound q.1
  have hnd := q.2.isTrail.edges_nodup
  have hfin : T.edgeSet.Finite := Set.toFinite _
  have h2 : (q.1.edges.map edgeWeight).sum ≤ totalWeight T := by
    rw [← List.sum_toFinset _ hnd, totalWeight, finsum_mem_eq_finite_toFinset_sum _ hfin]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rw [List.mem_toFinset] at he
      rw [Set.Finite.mem_toFinset]
      exact q.1.edges_subset_edgeSet he
    · exact fun e _ _ => edgeWeight_nonneg e
  have hab : chebyshev a b = 2 := by
    change chebyshev ((0, 0) : ℤ × ℤ) (2, 0) = 2
    decide
  change totalWeight T ≤ (1 : ℕ) at hW
  push_cast at hW
  linarith

/-- The decision problem rejects the well-formed far pair with bound `1`. -/
example : RectilinearSteinerTree.WellFormed far ∧
    lInfinitySteinerTreeDec (bitEncode far) = false := by
  refine ⟨by unfold RectilinearSteinerTree.WellFormed; decide, ?_⟩
  simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, far_infeasible]

/-- Well-formedness requires a positive bound, though one point meets bound `0`. -/
example : ¬ RectilinearSteinerTree.WellFormed (single 0) ∧ LInfinitySteinerTreeFeasible (single 0) ∧
    lInfinitySteinerTreeDec (bitEncode (single 0)) = false := by
  have hw : ¬ RectilinearSteinerTree.WellFormed (single 0) := by
    unfold RectilinearSteinerTree.WellFormed; decide
  exact ⟨hw, single_feasible 0, by simp [lInfinitySteinerTreeDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : lInfinitySteinerTreeDec [true] = false := by
  have h : bitDecode (α := RectilinearSteinerTreeInstance) [true] = none := rfl
  simp [lInfinitySteinerTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.LInfinitySteinerTree
