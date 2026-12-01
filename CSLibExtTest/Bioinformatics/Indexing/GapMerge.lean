/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.GapMerge
meta import CSLibExt.Bioinformatics.Indexing.GapMerge
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Fin.VecNotation

/-!
# Dense Gap merge tests

The independent oracle sorts positions in the concatenated terminated text. Characters at
word starts wrap to the marker of that word, not to the preceding word in the concatenation.
Every depth is also checked against direct sorting by truncated per-word suffix, stream and
full context. No timing or I/O claim is tested here.
-/

open Cslib.Bioinformatics.Indexing.GapMerge Cslib.Algorithms.Lean.SuffixArray

namespace CslibTest.Bioinformatics.Indexing.GapMerge

private def verify {m σ k : Nat} (w : Fin m → List (Fin σ)) (g : Fin m → Fin k) : Bool := Id.run do
  let records := (List.finRange m).flatMap fun i =>
    let ordinary := (w i).map fun a => m + a.val
    let word := ordinary ++ [i.val]
    (List.range word.length).map fun j =>
      (g i, i.val, j, word.getD j 0, if j = 0 then i.val else word.getD (j - 1) 0, word.drop j)
  let text := records.map fun r => r.2.2.2.1
  let sa := suffixArray text
  let final := sa.filterMap fun j => records[j]?
  let q := sourceBWTs w g
  let actual := merge q
  let expectedLcp := adjLcp text sa
  unless actual.bwt.map Fin.val == final.map (fun r => r.2.2.2.2.1) &&
      actual.lcps == expectedLcp && actual.depth == expectedLcp.max?.elim 0 (· + 1) do
    return false
  for h in List.range (actual.depth + 1) do
    let direct := records.mergeSort fun a b =>
      decide (toLex (a.2.2.2.2.2.take h, toLex (a.1, a.2.2.2.2.2)) ≤
        toLex (b.2.2.2.2.2.take h, toLex (b.1, b.2.2.2.2.2)))
    let z := levels q h
    let loc := fun s => (final.filter (fun r => r.1 == s)).map (fun r => (r.2.1, r.2.2.1))
    unless decode loc z == direct.map (fun r => (r.2.1, r.2.2.1)) &&
        interiorBits z == expectedLcp.map (fun n => decide (n < h)) do return false
  return true

private def fig : Fin 2 → List (Fin 3) := ![[0,1,2,0,1], [0,0,1,2,0,1,2]]

-- Fourteen tagged rows: the published caption omits one of the five consecutive `a`s.
#guard (merge (sourceBWTs fig id)).bwt.map Fin.val == [3,4,1,4,4,0,2,2,2,2,2,3,3,3]
#guard verify fig id
#guard verify fig (fun _ => (0 : Fin 1))
#guard verify (m := 0) (σ := 0) (k := 0) Fin.elim0 Fin.elim0
#guard verify (m := 1) (σ := 0) (fun _ => []) (fun _ => (1 : Fin 2))
#guard (merge (sourceBWTs (m := 2) (σ := 0) (fun _ => []) id)).depth == 1
#guard (merge (sourceBWTs (m := 2) (σ := 1) (fun _ => [0,0,0]) id)).depth == 4

private def words : List (List (Fin 2)) := [[], [0], [1], [0,0], [0,1], [1,0], [1,1]]

-- All ordered pairs up to length two, both assignments of each word to either stream.
#guard words.all fun u => words.all fun v => (List.finRange 2).all fun i =>
  (List.finRange 2).all fun j => verify (m := 2) ![u, v] ![i, j]

-- A stream can hold nonconsecutive string IDs; equal words must retain distinct marker order.
#guard verify (m := 4) (σ := 2) ![[1,0], [], [1,0], [0,0,0]] (k := 3) ![2,0,0,2]

-- A raw stream need not encode a terminated collection. Its only bucket never splits:
-- the row-count fuel runs out with one interior counter still increasing.
#guard Id.run do
  let q : Fin 1 → List (Fin 1) := fun _ => [0, 0]
  let r := merge q
  return r.depth == 2 && r.blocks == [[0, 0]] && interiorBits r.blocks == [false] &&
    r.lcps == [2] && pass q r.blocks == r.blocks

-- Empty blocks request nothing; an exhausted source contributes nothing to either operation.
#guard Id.run do
  let z : Blocks 1 := [[], [0], [0]]
  let q : Fin 1 → List (Fin 2) := fun _ => [1]
  return decode q z == [1] && pass q z == [[0]] && interiorBits z == [true]

-- Specification clients: these are proofs in a module with ordinary import visibility,
-- not interpreter checks. In particular a client can supply its own sorted source streams
-- to the merge theorem and interpret its output using individual word positions.
section SpecificationClients

variable {m σ k : Nat} (w : Fin m → List (Fin σ)) (g : Fin m → Fin k)

example (r : Row w) : (context w r).length = (w r.1).length - r.2.val + 1 := by
  unfold context
  simp

example (i : Fin m) : (preceding w ⟨i, 0⟩).val = i.val := by
  simp [preceding, marker]

example (i : Fin m) (p : Fin (w i).length) :
    (preceding w ⟨i, p.succ⟩).val = m + (w i)[p.val].val := by
  simp [preceding, letter]

example : localRows w g = fun s =>
    (((rows w).filter (fun r => g r.1 == s)).mergeSort
      (fun a b => decide (context w a ≤ context w b))) := rfl

example : fullRows w = (rows w).mergeSort fun a b => decide (context w a ≤ context w b) := rfl

example : (merge (fun s => (localRows w g s).map (preceding w))).bwt =
    (fullRows w).map (preceding w) := congrArg Result.bwt (merge_correct w g)

example : (merge (sourceBWTs w g)).lcps =
    adjacent (fun a b => lcp (context w a) (context w b)) (fullRows w) :=
  congrArg Result.lcps (merge_correct w g)

example (a b : Fin k) : interiorBits [[a, b], [], [a]] = [false, true] := rfl

example {α : Type*} (q : Fin k → List α) (s : Fin k) (a : α) (rest : List α)
    (hs : q s = a :: rest) : decode q [[s]] = [a] := by
  simp [decode, scan, hs]

example (a : Fin σ) : (singleCode (σ := σ) ⊥).val = 0 ∧
    (singleCode (σ := σ) (↑a)).val = 1 + a.val := ⟨rfl, rfl⟩

example (h : Nat) : interiorBits (pass (sourceBWTs w g) (levels (sourceBWTs w g) h)) =
    (interiorLCP w).map (fun n => decide (n < h + 1)) := by
  rw [pass_levels, interiorBits_levels]

end SpecificationClients

end CslibTest.Bioinformatics.Indexing.GapMerge
