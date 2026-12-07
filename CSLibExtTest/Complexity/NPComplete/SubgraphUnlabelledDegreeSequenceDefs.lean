/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SubgraphUnlabelledDegreeSequenceDefs

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphUnlabelledDegreeSequence

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SubgraphUnlabelledDegreeSequenceInstance) :
    subgraphUnlabelledDegreeSequenceDec (bitEncode i) = true ↔ WellFormed i ∧ SubgraphUnlabelledDegreeSequenceFeasible i := by
  simp [subgraphUnlabelledDegreeSequenceDec, bitDecode_bitEncode]

open Classical in
/-- Every vertex of the graph of an empty edge list has degree `0`. -/
private theorem degree_nil (v : Fin 2) : (Cslib.Complexity.Karp.edgeGraph 2 []).degree v = 0 :=
  Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
    rw [SimpleGraph.mem_neighborFinset] at hw
    simp [Cslib.Complexity.Karp.edgeGraph] at hw)

/-- Two isolated vertices have the degree sequence `0, 0`. -/
example :
    subgraphUnlabelledDegreeSequenceDec
        (bitEncode ((2, [], [0, 0]) : SubgraphUnlabelledDegreeSequenceInstance)) = true := by
  classical
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, [], List.Sublist.refl _, ?_⟩
  simp only [degree_nil, Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Without edges, no subgraph has the degree sequence `1, 1`. -/
example :
    WellFormed ((2, [], [1, 1]) : SubgraphUnlabelledDegreeSequenceInstance) ∧
      subgraphUnlabelledDegreeSequenceDec
        (bitEncode ((2, [], [1, 1]) : SubgraphUnlabelledDegreeSequenceInstance)) = false := by
  classical
  have hf : ¬ SubgraphUnlabelledDegreeSequenceFeasible
      ((2, [], [1, 1]) : SubgraphUnlabelledDegreeSequenceInstance) := by
    rintro ⟨es, hes, h⟩
    rw [List.sublist_nil.1 hes] at h
    simp only [degree_nil, Multiset.map_const', Finset.card_val, Finset.card_univ,
      Fintype.card_fin] at h
    revert h
    decide
  exact ⟨by unfold WellFormed; decide,
    by simp [subgraphUnlabelledDegreeSequenceDec, bitDecode_bitEncode, hf]⟩

/-- A degree list of the wrong length is malformed. -/
example :
    subgraphUnlabelledDegreeSequenceDec
        (bitEncode ((2, [], [0]) : SubgraphUnlabelledDegreeSequenceInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], [0]) : SubgraphUnlabelledDegreeSequenceInstance) := by
    unfold WellFormed; decide
  simp [subgraphUnlabelledDegreeSequenceDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : subgraphUnlabelledDegreeSequenceDec [true] = false := by
  have h : bitDecode (α := SubgraphUnlabelledDegreeSequenceInstance) [true] = none := rfl
  simp [subgraphUnlabelledDegreeSequenceDec, h]

end MetaMathlibExt.Complexity.NPComplete.SubgraphUnlabelledDegreeSequence
