/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphEmitterValidRuns

/-! # Physical row-payload length bounds

The row printer uses only the canonical natural codes zero, one, and two. Its nested list
framing has a fixed linear bound per row; the graph gadget therefore has a quadratic payload.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding

private theorem encode_small_nat (c : ℕ) (hc : c ≤ 2) : (bitEncode c).length ≤ 2 := by
  rw [bitEncode_nat]
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

private theorem encode_small_row (row : List ℕ) (hr : ∀ c ∈ row, c ≤ 2) :
    (bitEncode row).length ≤ 5 * row.length := by
  induction row with
  | nil => exact le_rfl
  | cons c row ih =>
    have hc := encode_small_nat c (hr c (by simp))
    have ht := ih (fun x hx => hr x (by simp [hx]))
    change (delimit (bitEncode c) ++ bitEncode row).length ≤ 5 * (row.length + 1)
    rw [List.length_append, length_delimit]
    omega

private theorem tagged_length (bits : List Bool) :
    (bits.flatMap (fun b => [true, b])).length = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [ih]; omega

-- Every canonical row chunk has at most twenty bits per column plus two closing bits.
theorem rowChunk_length_le (width : ℕ) (e : PhaseConstraint) :
    (EmitRow.rowChunk width e).length ≤ 20 * width + 2 := by
  have hv : ∀ c ∈ constraintRow width e, c ≤ 2 := by
    intro c hc
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    split_ifs <;> simp
  have hl := encode_small_row (constraintRow width e) hv
  have hw : (constraintRow width e).length = width := by simp [constraintRow]
  have he : EmitRow.rowChunk width e =
      (delimit (bitEncode (constraintRow width e))).flatMap (fun b => [true, b]) := rfl
  rw [he, tagged_length, length_delimit]
  rw [hw] at hl
  omega

private theorem flatMap_length_le {α : Type} (f : α → List Bool) (xs : List α) (b : ℕ)
    (hf : ∀ a ∈ xs, (f a).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hf a (by simp)
    have ht := ih (fun x hx => hf x (by simp [hx]))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

-- The remaining vertex batches retain all twelve repetitions, with a linear bound per vertex.
theorem vertexBatchChunks_length_le (n i count : ℕ) :
    (vertexBatchChunks n i count).length ≤ count * (12 * (20 * (3 * n + 1) + 2)) := by
  induction count generalizing i with
  | zero => simp [vertexBatchChunks]
  | succ count ih =>
    have hv := flatMap_length_le (EmitRow.rowChunk (3 * n + 1)) (vertexConstraints i)
      (20 * (3 * n + 1) + 2) (fun e _ => rowChunk_length_le _ e)
    have hl : (vertexConstraints i).length = 12 := by simp [vertexConstraints]
    rw [hl] at hv
    have ht := ih (i + 1)
    simp only [vertexBatchChunks, List.length_append, Nat.add_mul, Nat.one_mul]
    omega

-- Nonloop edge batches retain their exact nine-row order and multiplicity.
theorem edgeBatchChunks_length_le (n : ℕ) (es : List (ℕ × ℕ)) :
    (edgeBatchChunks n es).length ≤ (nonloops es).length * (9 * (20 * (3 * n + 1) + 2)) := by
  apply flatMap_length_le
  intro e _
  have he := flatMap_length_le (EmitRow.rowChunk (3 * n + 1)) (edgeConstraints e)
    (20 * (3 * n + 1) + 2) (fun c _ => rowChunk_length_le _ c)
  have hl : (edgeConstraints e).length = 9 := by obtain ⟨u, v⟩ := e; simp [edgeConstraints]
  rwa [hl] at he

-- The complete graph payload is bounded by its vertex and nonloop row counts.
theorem graphChunks_length_le (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphChunks n es).length ≤
      (12 * n + 9 * (nonloops es).length) * (20 * (3 * n + 1) + 2) := by
  have hv := vertexBatchChunks_length_le n 0 n
  have he := edgeBatchChunks_length_le n es
  simp only [graphChunks, List.length_append]
  nlinarith

-- Every physical edge word contains both endpoint delimiters.
theorem edgeWords_length_ge (es : List (ℕ × ℕ)) : es.length ≤ (edgeWords es).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [edgeWords, List.flatMap_cons, edgeWord, List.length_append, List.length_cons,
      List.length_replicate, List.length_nil, MetaMathlibExt.TM2Program.cnt] at *
    omega

-- The displayed complete valid-graph execution bound, before the generic host cleanup.
def validTime (n : ℕ) (es : List (ℕ × ℕ)) : ℕ :=
  n + 1 + (n * (12 * (54 * n + 50) + 2) + 1) + es.length * (505 * n + 469) + 1 +
    (711 * (4 * n + 3 * (nonloops es).length) + 709 * (3 * n + 1) +
      (graphChunks n es).length + 614)

-- The real complete valid-word run has a quadratic bound in the physical input length.
theorem validTime_length_le (n : ℕ) (es : List (ℕ × ℕ)) :
    validTime n es ≤ 100000 * (n + 1 + (edgeWords es).length + 1) ^ 2 := by
  let L := n + 1 + (edgeWords es).length
  have hn : n ≤ L := by dsimp [L]; omega
  have hes : es.length ≤ L := (edgeWords_length_ge es).trans (by dsimp [L]; omega)
  have hnon : (nonloops es).length ≤ es.length := List.length_filter_le _ _
  have hbs := graphChunks_length_le n es
  have h1 : 12 * n + 9 * (nonloops es).length ≤ 21 * L := by omega
  have h2 : 20 * (3 * n + 1) + 2 ≤ 60 * L + 22 := by omega
  have hprod := Nat.mul_le_mul h1 h2
  have hbits : (graphChunks n es).length ≤ 21 * L * (60 * L + 22) := hbs.trans hprod
  have hvprod := Nat.mul_le_mul hn (show 12 * (54 * n + 50) + 2 ≤
      12 * (54 * L + 50) + 2 by omega)
  have heprod := Nat.mul_le_mul hes (show 505 * n + 469 ≤ 505 * L + 469 by omega)
  change validTime n es ≤ 100000 * (L + 1) ^ 2
  dsimp only [validTime]
  nlinarith

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget.EmitMwer
