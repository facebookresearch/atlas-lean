/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterStreamRuns

/-! # Complete execution on valid physical graph words

The vertex, accepted-edge stream and final conversion phases compose on the real machine.
Malformed-word rejection and a polynomial bound in the original word length are separate.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding

private theorem vertexState_to_edgeState (n : ℕ) (xs z : List Bool) :
    vertexState n n xs z = edgeState n (4 * n) 0 0 xs z := by
  funext k
  cases k <;> simp [vertexState, edgeState]

/-- All valid graph-word row payloads, before width and budget framing. -/
def graphChunks (n : ℕ) (es : List (ℕ × ℕ)) : List Bool :=
  vertexBatchChunks n 0 n ++ edgeBatchChunks n es

-- The complete physical main machine executes every valid graph word.
theorem run_valid_graph (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (flag : Bool) :
    ∃ U, RunLe prog
      (n + 1 + (n * (12 * (54 * n + 50) + 2) + 1) +
        es.length * (505 * n + 469) + 1 +
        (711 * (4 * n + 3 * (nonloops es).length) + 709 * (3 * n + 1) +
          (graphChunks n es).length + 614))
      ⟨some .readN, flag, prefixState 0 (cnt true n ++ false :: edgeWords es)⟩
      ⟨some .done, false, U⟩ ∧
      U .O = delimit (Computability.encodeNat (3 * n + 1)) ++ graphChunks n es ++
        [false] ++ Computability.encodeNat (4 * n + 3 * (nonloops es).length) := by
  have r0 := run_readN_count n (edgeWords es) flag
  rw [vertexStart_eq] at r0
  have r1 := run_vertices n n 0 (by omega) (edgeWords es) [] false
  rw [vertexState_to_edgeState] at r1
  obtain ⟨w2, r2⟩ := run_edge_stream n es hes (4 * n)
    ((vertexBatchChunks n 0 n).reverse ++ []) false
  have hchunks : (edgeBatchChunks n es).reverse ++
      ((vertexBatchChunks n 0 n).reverse ++ []) = (graphChunks n es).reverse := by
    simp [graphChunks, List.reverse_append]
  rw [hchunks] at r2
  let S := edgeState n (4 * n + 3 * (nonloops es).length) 0 0 [] (graphChunks n es).reverse
  have r3 := run_edgeRead_empty true w2 S rfl
  obtain ⟨U, r4, ho⟩ := run_finish (4 * n + 3 * (nonloops es).length) (3 * n + 1)
    (graphChunks n es) [] true S rfl rfl rfl rfl rfl rfl rfl rfl
  have rr := ((((r0.le le_rfl).trans r1).trans r2).trans (r3.le le_rfl)).trans r4
  refine ⟨U, rr, ?_⟩
  simpa only [List.append_nil, List.singleton_append, List.append_assoc] using ho

private theorem vertexBatchChunks_eq_range (n i count : ℕ) :
    vertexBatchChunks n i count =
      (List.range' i count).flatMap fun j =>
        (vertexConstraints j).flatMap (EmitRow.rowChunk (3 * n + 1)) := by
  induction count generalizing i with
  | zero => simp [vertexBatchChunks]
  | succ count ih => simp [vertexBatchChunks, List.range'_succ, ih]

private theorem delimit_append_payload (xs ys : List Bool) :
    delimit (xs ++ ys) = xs.flatMap (fun b => [true, b]) ++ delimit ys := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [delimit, ih]

private theorem delimit_rows (rows : List (List ℕ)) :
    delimit (bitEncode rows) =
      rows.flatMap (fun r => (delimit (bitEncode r)).flatMap fun b => [true, b]) ++ [false] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change delimit (delimit (bitEncode row) ++ bitEncode rows) = _
    rw [delimit_append_payload, ih]
    simp [List.append_assoc]

-- The composed row chunks are the exact canonical list-of-rows payload.
theorem graphChunks_canonical (n : ℕ) (es : List (ℕ × ℕ)) :
    graphChunks n es ++ [false] =
      delimit (bitEncode ((constraints n es).map (constraintRow (3 * n + 1)))) := by
  rw [delimit_rows]
  have he : EmitRow.rowChunk (3 * n + 1) =
      fun e => (delimit (bitEncode (constraintRow (3 * n + 1) e))).flatMap
        (fun b => [true, b]) := rfl
  simp [graphChunks, vertexBatchChunks_eq_range, List.range'_eq_map_range,
    edgeBatchChunks, constraints, he, List.flatMap_append, List.flatMap_assoc, List.flatMap_map]

private theorem pair_encoding {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (a : α) (b : β) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

-- The complete physical output is exactly the pre-existing canonical matrix encoding.
theorem run_valid_graph_canonical (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (flag : Bool) :
    ∃ U, RunLe prog
      (n + 1 + (n * (12 * (54 * n + 50) + 2) + 1) +
        es.length * (505 * n + 469) + 1 +
        (711 * (4 * n + 3 * (nonloops es).length) + 709 * (3 * n + 1) +
          (graphChunks n es).length + 614))
      ⟨some .readN, flag, prefixState 0 (cnt true n ++ false :: edgeWords es)⟩
      ⟨some .done, false, U⟩ ∧ U .O = bitEncode (instanceOfGraph n es) := by
  obtain ⟨U, hr, ho⟩ := run_valid_graph n es hes flag
  refine ⟨U, hr, ?_⟩
  rw [instanceOfGraph, pair_encoding, pair_encoding, ← graphChunks_canonical]
  simpa only [List.append_assoc, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat] using ho

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
