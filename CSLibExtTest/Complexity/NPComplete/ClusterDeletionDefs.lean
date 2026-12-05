/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ClusterDeletionDefs

namespace MetaMathlibExt.Complexity.NPComplete.ClusterDeletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : ClusterDeletionInstance) :
    clusterDeletionDec (bitEncode i) = true ↔ WellFormed i ∧ ClusterDeletionFeasible i := by
  simp [clusterDeletionDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` with deletion budget `K`. -/
private abbrev path (K : ℕ) : ClusterDeletionInstance := (3, [(0, 1), (1, 2)], K)

/-- The edge `0 - 1` beside the isolated vertex `2`. -/
private abbrev edge01 : SimpleGraph (Fin 3) := Cslib.Complexity.Karp.edgeGraph 3 [(0, 1)]

/-- A complete graph is a cluster graph. -/
example : IsClusterGraph (⊤ : SimpleGraph (Fin 3)) := fun _ _ h _ => h

/-- A path on three vertices is not a cluster graph: its ends are connected but not adjacent. -/
example : ¬ IsClusterGraph (Graph (path 0)) := by
  intro h
  have a01 : (Graph (path 0)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have a12 : (Graph (path 0)).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have := h 0 2 (by decide) (a01.reachable.trans a12.reachable)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this

/-- A walk in `edge01` that starts at the isolated vertex `2` stays there. -/
private theorem edge01_stay {a b : Fin 3} (p : edge01.Walk a b) : a = 2 → b = 2 := by
  induction p with
  | nil => exact id
  | cons h _ ih =>
    rintro rfl
    simp [Cslib.Complexity.Karp.edgeGraph] at h

/-- `edge01` is a cluster graph: its components are an edge and a vertex. -/
private theorem edge01_cluster : IsClusterGraph edge01 := by
  have key : ∀ u v : Fin 3, u ≠ v → u ≠ 2 → v ≠ 2 → edge01.Adj u v := by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  rintro u v huv ⟨p⟩
  by_cases hu : u = 2
  · exact absurd (hu.trans (edge01_stay p hu).symm) huv
  · by_cases hv : v = 2
    · exact absurd (edge01_stay p.reverse hv) hu
    · exact key u v huv hu hv

/-- Deleting the edge `1 - 2` from the path leaves `edge01`, a cluster graph. -/
private theorem path1_feasible : ClusterDeletionFeasible (path 1) := by
  refine ⟨edge01, fun u v h => ?_, ?_, edge01_cluster⟩
  · revert u v h
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    decide
  · have hd : (Graph (path 1)).edgeSet \ edge01.edgeSet = {s(1, 2)} := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Set.mem_sdiff, SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff,
          Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
        revert a b
        decide
    rw [hd, Set.ncard_singleton]

/-- The decision problem accepts the path with budget `1`. -/
example : clusterDeletionDec (bitEncode (path 1)) = true := by
  have hw : WellFormed (path 1) := by unfold WellFormed; decide
  simp [clusterDeletionDec, bitDecode_bitEncode, hw, path1_feasible]

/-- With no deletions the path itself would have to be a cluster graph. -/
private theorem path0_infeasible : ¬ ClusterDeletionFeasible (path 0) := by
  rintro ⟨H, hle, hcard, hcl⟩
  have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hcard)
  have sub : ∀ u v, (Graph (path 0)).Adj u v → H.Adj u v := fun u v h => by
    by_contra hn
    have hm : s(u, v) ∈ (Graph (path 0)).edgeSet \ H.edgeSet := ⟨h, hn⟩
    rw [hemp] at hm
    exact hm
  have a01 := sub 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have a12 := sub 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have h02 := hle (hcl 0 2 (by decide) (a01.reachable.trans a12.reachable))
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h02

/-- The decision problem rejects the well-formed path with budget `0`. -/
example : WellFormed (path 0) ∧ clusterDeletionDec (bitEncode (path 0)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [clusterDeletionDec, bitDecode_bitEncode, path0_infeasible]

/-- The path with its first edge listed in both directions draws the same graph, so it is
feasible with budget `1`, but malformed. -/
example : ClusterDeletionFeasible ((3, [(0, 1), (1, 0), (1, 2)], 1) : ClusterDeletionInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 0), (1, 2)], 1) : ClusterDeletionInstance) := by
  have heq : Graph ((3, [(0, 1), (1, 0), (1, 2)], 1) : ClusterDeletionInstance) =
      Graph (path 1) := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert u v
    decide
  refine ⟨?_, by unfold WellFormed; decide⟩
  unfold ClusterDeletionFeasible
  rw [heq]
  exact path1_feasible

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : clusterDeletionDec [true] = false := by
  have h : bitDecode (α := ClusterDeletionInstance) [true] = none := rfl
  simp [clusterDeletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.ClusterDeletion
