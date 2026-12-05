/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
meta import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn

/-! # Strand-orbit construction tests

The reference walks concrete reads on both strands by starting position, using neither the
production window enumerator nor its signed-edge normalizer. Compare support, not coverage.
-/

namespace Cslib.Bioinformatics.Assembly.BidirectedDeBruijnTest

open BidirectedDeBruijn

private abbrev Word := List (Fin 4)
private abbrev A : Fin 4 := 0
private abbrev C : Fin 4 := 1
private abbrev G : Fin 4 := 2
private abbrev T : Fin 4 := 3

private def strand (w : Word) : Word := w.reverse.map fun x => [T, G, C, A][x.val]!

private def rawPairs (k : ℕ) (r : Word) : List (Word × Word) :=
  (List.range (r.length - k)).map fun i => ((r.drop i).take k, (r.drop (i + 1)).take k)

private def agrees (k : ℕ) (rs : List Word) : Bool := Id.run do
  let both := rs ++ rs.map strand
  let expected := both.flatMap (rawPairs k)
  let tab := dnaEdges k rs
  let actual := tab.flatMap fun d => [directed dnaComplement d, directed dnaComplement (flip d)]
  let v := vertices dnaComplement k rs
  let words := both.flatMap fun r => (List.range (r.length + 1 - k)).map fun i => (r.drop i).take k
  let decoded := v ++ v.map strand
  return expected.all actual.contains && actual.all expected.contains &&
    words.all decoded.contains && decoded.all words.contains && tab.isPerm (edges dnaComplement k rs)

private def wordsOfLength : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun w => [A, C, G, T].map (· :: w)

-- All two- and four-letter windows, including every fixed edge at these orders.
#guard (wordsOfLength 2).all fun w => agrees 1 [w]
#guard (wordsOfLength 4).all fun w => agrees 3 [w]

private def reads : List Word := [[], [A], [A,T], [T,A], [A,A], [T,T], [A,C,T],
  [A,T,A,T], [A,A,T,G,C,A,T,C], [G,G,A,C], [A,A,G,T,A], [C,C]]

#guard [1,3,5].all fun k => reads.all fun r => reads.all fun s => agrees k [r,s]

-- The two self-RC loops remain distinct from each other and from the AA/TT orbit.
#guard (dnaEdges 1 [[A,A],[A,T],[T,A],[T,T],[T,T]]).map (directed dnaComplement) ==
  [([A],[A]), ([A],[T]), ([T],[A])]
#guard dnaEdges 1 [[A,A]] == dnaEdges 1 [[T,T]]
#guard dnaEdges 1 [[A,T]] != dnaEdges 1 [[T,A]]
#guard flip (windowDart dnaComplement [A,T,A,T]) == windowDart dnaComplement [A,T,A,T]
#guard rc dnaComplement [A,T] == [A,T]

-- Isolates and read boundaries: the single observed ACT contributes a vertex but no edge.
#guard vertices dnaComplement 3 [[A,C,T]] == [[A,C,T]]
#guard dnaEdges 3 [[A,C,T]] == []
#guard dnaEdges 1 [[A],[T]] == []
#guard !(rawPairs 3 [A,A,T,G,C,A,T,C]).contains ([A,A,T], [A,T,C])

-- At even order the table still computes, but a self-RC endpoint cannot switch its stored sign.
#guard rc dnaComplement [A,A,T] == [A,T,T]
#guard dnaEdges 2 [[A,A,T]] != dnaEdges 2 [[A,T,T]]
#guard edges dnaComplement 2 [[A,A,T]] != edges dnaComplement 2 [[A,T,T]]
#guard windowDart dnaComplement [A,T,T] != flip (windowDart dnaComplement [A,A,T])

-- Oddness alone does not give a unique sign when the complement fixes a letter.
#guard decode id (toLex ([A], false)) == [A] && decode id (toLex ([A], true)) == [A]

-- Leading zeroes and both strand digits are part of the fixed-width digit vector.
#guard (dnaKey (k := 1) ⟨windowDart dnaComplement [A,T], by constructor <;> rfl⟩).toList
  == [0,0,0,1]
#guard (dnaKey (k := 1) ⟨windowDart dnaComplement [T,A], by constructor <;> rfl⟩).toList
  == [0,1,0,0]

-- Clients can recover an observed contiguous window without unfolding either table.
example {k : ℕ} {rs : List Word} {d : Dart (Fin 4)} (hd : d ∈ dnaEdges k rs) :
    ∃ r ∈ rs, ∃ w : Word, w.length = k + 1 ∧ w <:+: r ∧ normal (windowDart dnaComplement w) = d := by
  obtain ⟨r, hr, w, hw, he⟩ := mem_edges.mp (mem_dnaEdges.mp hd)
  exact ⟨r, hr, w, (mem_kmers_iff.mp hw).1, (mem_kmers_iff.mp hw).2, he⟩

end Cslib.Bioinformatics.Assembly.BidirectedDeBruijnTest
