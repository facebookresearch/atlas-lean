/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFourDefs

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : ConnectedVertexCoverPlanarMaxDegreeFourInstance) :
    connectedVertexCoverPlanarMaxDegreeFourDec (bitEncode i) = true ↔ WellFormed i ∧ ConnectedVertexCoverPlanarMaxDegreeFourFeasible i := by
  simp [connectedVertexCoverPlanarMaxDegreeFourDec, bitDecode_bitEncode]

/-- A graph without edges is planar, with its vertices on the x-axis. -/
private theorem isPlanar_nil (n K : ℕ) :
    (Graph ((n, [], K) : ConnectedVertexCoverPlanarMaxDegreeFourInstance)).IsPlanar :=
  Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => Fin.ext (by simpa using congrArg Prod.fst h),
    fun v w h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h,
    fun v w x y h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h⟩

open Classical in
/-- A graph without edges has every degree `0`. -/
private theorem degree_nil (n K : ℕ) (v : Fin n) :
    (Graph ((n, [], K) : ConnectedVertexCoverPlanarMaxDegreeFourInstance)).degree v = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hw)

/-- A single vertex covers the edgeless graph on one vertex, and induces a connected subgraph. -/
example :
    connectedVertexCoverPlanarMaxDegreeFourDec
        (bitEncode ((1, [], 1) : ConnectedVertexCoverPlanarMaxDegreeFourInstance)) = true := by
  have : Nonempty (↑(Finset.univ : Finset (Fin 1)) : Set (Fin 1)) := ⟨⟨0, by simp⟩⟩
  exact (dec_bitEncode _).2 ⟨⟨by decide, isPlanar_nil _ _, fun v => by rw [degree_nil]; omega,
    by decide, by decide⟩, Finset.univ, by simp, fun v w _ => Or.inl (Finset.mem_coe.2 (Finset.mem_univ _)),
    ⟨fun u v => by rw [Subsingleton.elim u v]⟩⟩

/-- The empty set induces no connected subgraph, so the edgeless graph on two vertices still
needs a vertex; `IsVertexCover` itself holds for the empty set. -/
example :
    (Graph ((2, [], 1) : ConnectedVertexCoverPlanarMaxDegreeFourInstance)).IsVertexCover ∅ :=
  fun v w h => by simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- A bound above the number of vertices, and a self-loop, are malformed. -/
example :
    connectedVertexCoverPlanarMaxDegreeFourDec
        (bitEncode ((1, [], 2) : ConnectedVertexCoverPlanarMaxDegreeFourInstance)) = false ∧
      ¬ WellFormed ((2, [(1, 1)], 1) : ConnectedVertexCoverPlanarMaxDegreeFourInstance) := by
  have hw : ¬ WellFormed ((1, [], 2) : ConnectedVertexCoverPlanarMaxDegreeFourInstance) :=
    fun h => absurd h.2.2.2.2 (by decide)
  exact ⟨by simp [connectedVertexCoverPlanarMaxDegreeFourDec, bitDecode_bitEncode, hw],
    fun h => absurd h.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : connectedVertexCoverPlanarMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := ConnectedVertexCoverPlanarMaxDegreeFourInstance) [true] = none := rfl
  simp [connectedVertexCoverPlanarMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedVertexCoverPlanarMaxDegreeFour
