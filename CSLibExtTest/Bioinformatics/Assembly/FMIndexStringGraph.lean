/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.FMIndexStringGraph

/-!
# Tests for the FM-index construction of the string graph

Concrete checks of every public definition of
`Cslib.Bioinformatics.Assembly.FMIndexStringGraph`. The main fixture is the five reads
`r1 = ccgtaca`, `r2 = tcgtaca`, `r3 = tacatgt`, `r4 = catgtag`, `r5 = catgtcc` over `ℕ`
(`a = 0`, `c = 1`, `g = 2`, `t = 3`), shaped like the arc-set example of the source: its overlap
graph has 14 arcs, of which `(r1, r4, 2)`, `(r1, r5, 2)`, `(r2, r4, 2)` and `(r2, r5, 2)` are
transitive (through `(r3, r4, 5)` and `(r3, r5, 5)`); the other 10, including the self-loops
`(r3, r3, 1)` and `(r5, r5, 1)` and both arcs `(r5, r1, 1)` and `(r5, r1, 2)`, are irreducible.
The expected sets below were computed independently by brute force from the definitions.

Transitive arcs are tested on an arc whose left extension has a shorter extension as a prefix but
not as a suffix, on two arcs between the same two reads (`{111, 115}`), on read sets that are not
substring-free where two arcs have equal left extensions or equal overlap lengths
(`{25, 125, 56}`), and on a non-read; arc-sets on wrong extensions, overlaps, destinations, an
extension that occurs but not as a suffix, and origins outside the read set; correctness on
missing and vacuous destinations; potential overlaps on a suffix that occurs only as a suffix, a
whole read, the empty string and an absent letter.

The FSG algorithm runs on string queries computed from the five reads: it outputs exactly the 10
irreducible arcs, each once, and fewer with too little fuel or a letter missing from the alphabet.
The processed clusters are checked for the arcs `(r1, r3, 4)` and `(r5, r1, 1)` (4 and 7
clusters, the suffixes of their extensions) and for the transitive arc `(r1, r4, 2)`, and the 12
potential overlaps and the 35 arc-sets handled are counted. On the three reads
`{123, 234, 345}`, the queries computed by backward search on the FM-index alone match the counts
of the reads, the rows of the Burrows–Wheeler matrix decode to the reads, and FSG outputs the
rows of the two arcs of the string graph; the sorted rotations of their text (computed
independently) are proved from `pairwise_sortedRotations`, so that these checks evaluate. The
terminal test, the destination set and the extension of clusters are also checked on constant
queries, and the terminal test on queries with `substr = pref ≠ suff`.
-/

@[expose] public section

namespace CSLibExtTest.Bioinformatics.Assembly.FMIndexStringGraph

open Cslib.Bioinformatics.Assembly.FMIndexStringGraph
open Cslib.Bioinformatics.Assembly.SuffixPrefixMatch
open Cslib.Bioinformatics.Assembly.StringGraphConstruction
open Cslib.Bioinformatics.Indexing.BWT
open Cslib.Algorithms.Lean.StringMatching (occurrences)

/-- **Read `ccgtaca`.** With `a = 0`, `c = 1`, `g = 2`, `t = 3`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def r1 : List ℕ := [1, 1, 2, 3, 0, 1, 0]

/-- **Read `tcgtaca`.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def r2 : List ℕ := [3, 1, 2, 3, 0, 1, 0]

/-- **Read `tacatgt`.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def r3 : List ℕ := [3, 0, 1, 0, 3, 2, 3]

/-- **Read `catgtag`.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def r4 : List ℕ := [1, 0, 3, 2, 3, 0, 2]

/-- **Read `catgtcc`.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def r5 : List ℕ := [1, 0, 3, 2, 3, 1, 1]

/-- **The five reads as a list.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def L5 : List (List ℕ) := [r1, r2, r3, r4, r5]

/-- **The five reads as a finite set.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Table 1 (arc-sets of five reads). -/
def R5 : Finset (List ℕ) := {r1, r2, r3, r4, r5}

/-- **The DNA alphabet.** The letters `0, 1, 2, 3` (`a, c, g, t`).

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (a
constant alphabet). -/
def G4 : List ℕ := [0, 1, 2, 3]

/-- **The string graph of the five reads.** The 10 irreducible arcs, computed by brute force.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2 (the
string graph). -/
def SG5 : List (List ℕ × List ℕ × ℕ) :=
  [(r1, r3, 4), (r2, r3, 4), (r3, r2, 1), (r3, r3, 1), (r3, r4, 5), (r3, r5, 5), (r5, r1, 1),
    (r5, r1, 2), (r5, r4, 1), (r5, r5, 1)]

/-- **String queries computed from a list of reads.** The four counts and lists of the FSG
algorithm, with the reads themselves as identifiers.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the
queries `suff`, `pref`, `substr` and `listpref`). -/
def listQueries (rs : List (List ℕ)) : Queries ℕ (List ℕ) where
  suff ω := rs.countP fun r => decide (ω <:+ r)
  pref ω := rs.countP fun r => decide (ω <+: r)
  substr ω := (rs.map fun r => (occurrences ω r).length).sum
  listpref ω := rs.filter fun r => decide (ω <+: r)

/-- **The queries computed from the reads are faithful.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3 (the
queries `suff`, `pref`, `substr` and `listpref`). -/
theorem listQueries_isFaithful (rs : List (List ℕ)) :
    IsFaithful (listQueries rs) rs id where
  suff _ _ := rfl
  pref _ _ := rfl
  substr _ _ := rfl
  listpref _ _ := by simp [listQueries]
  inj _ _ i j _ _ _ _ h := h

theorem L5_nodup : L5.Nodup := by decide

theorem L5_substringFree : SubstringFree {r | r ∈ L5} := by
  have : ∀ r ∈ L5, ∀ s ∈ L5, r <:+: s → r = s := by decide
  exact this

theorem R5_substringFree : SubstringFree (R5 : Set (List ℕ)) := by
  have : ∀ r ∈ R5, ∀ s ∈ R5, r <:+: s → r = s := by decide
  exact this

/-! ### Reads with a suffix or a prefix -/

example : r1 ∈ readsWithSuffix (R5 : Set (List ℕ)) [1, 0] := ⟨by decide, by decide⟩
example : r3 ∉ readsWithSuffix (R5 : Set (List ℕ)) [1, 0] := fun h => absurd h.2 (by decide)
example : [5, 1, 0] ∉ readsWithSuffix (R5 : Set (List ℕ)) [1, 0] :=
  fun h => absurd h.1 (by decide)
example : r4 ∈ readsWithPrefix (R5 : Set (List ℕ)) [1, 0] := ⟨by decide, by decide⟩
example : r1 ∉ readsWithPrefix (R5 : Set (List ℕ)) [1, 0] := fun h => absurd h.2 (by decide)
example : [1, 0, 5] ∉ readsWithPrefix (R5 : Set (List ℕ)) [1, 0] :=
  fun h => absurd h.1 (by decide)

/-! ### Transitive and irreducible arcs -/

-- Transitive through `(r3, r4, 5)`, whose left extension `ta` is a suffix of `ccgta`.
example : IsTransitiveArc (R5 : Set (List ℕ)) r1 r4 2 := by decide
example : IsTransitiveArc (R5 : Set (List ℕ)) r2 r5 2 := by decide
example : ¬IsIrreducibleArc (R5 : Set (List ℕ)) r1 r4 2 := by decide
-- `catgt` (from `(r5, r1, 2)`) is a prefix, not a suffix, of `catgtc`.
example : ¬IsTransitiveArc (R5 : Set (List ℕ)) r5 r1 1 := by decide
example : IsIrreducibleArc (R5 : Set (List ℕ)) r5 r1 1 := by decide
example : IsIrreducibleArc (R5 : Set (List ℕ)) r5 r1 2 := by decide
example : IsIrreducibleArc (R5 : Set (List ℕ)) r3 r4 5 := by decide
example : IsIrreducibleArc (R5 : Set (List ℕ)) r3 r3 1 := by decide
example : IsIrreducibleArc (R5 : Set (List ℕ)) r5 r5 1 := by decide
-- Not arcs: no overlap of length 3, and a whole read is no overlap.
example : ¬IsTransitiveArc (R5 : Set (List ℕ)) r1 r3 3 := by decide
example : ¬IsIrreducibleArc (R5 : Set (List ℕ)) r1 r3 3 := by decide
example : ¬IsIrreducibleArc (R5 : Set (List ℕ)) r3 r3 7 := by decide

/-- **A read set with equal left extensions.** `{15, 156, 567}` is not substring-free; its arcs
`(15, 567, 1)` and `(156, 567, 2)` have the same left extension `1`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(transitive arcs: another arc whose extension is a suffix). -/
def Req : Finset (List ℕ) := {[1, 5], [1, 5, 6], [5, 6, 7]}

example : IsTransitiveArc (Req : Set (List ℕ)) [1, 5] [5, 6, 7] 1 := by decide
example : IsTransitiveArc (Req : Set (List ℕ)) [1, 5, 6] [5, 6, 7] 2 := by decide
example : ¬IsIrreducibleArc (Req : Set (List ℕ)) [1, 5, 6] [5, 6, 7] 2 := by decide
-- `917` is no read, so `(917, 567, 1)` is no arc although `(15, 567, 1)` has extension `1`.
example : ¬IsTransitiveArc (Req : Set (List ℕ)) [9, 1, 7] [5, 6, 7] 1 := by decide
example : ¬IsPotentialOverlap (Req : Set (List ℕ)) [1, 5] := by decide

/-- **Two arcs between the same two reads.** In `{111, 115}`, the arcs `(111, 115, 1)` and
`(111, 115, 2)` have left extensions `11` and `1`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(transitive arcs: another arc whose extension is a suffix). -/
def R11 : Finset (List ℕ) := {[1, 1, 1], [1, 1, 5]}

example : IsTransitiveArc (R11 : Set (List ℕ)) [1, 1, 1] [1, 1, 5] 1 := by decide
example : IsIrreducibleArc (R11 : Set (List ℕ)) [1, 1, 1] [1, 1, 5] 2 := by decide

/-- **Two arcs with the same overlap length.** `{25, 125, 56}` is not substring-free; its arcs
`(125, 56, 1)` and `(25, 56, 1)` have the same overlap `5`, and the left extension `2` of the
second is a suffix of the left extension `12` of the first.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(transitive arcs: another arc whose extension is a suffix). -/
def Rlen : Finset (List ℕ) := {[2, 5], [1, 2, 5], [5, 6]}

example : IsTransitiveArc (Rlen : Set (List ℕ)) [1, 2, 5] [5, 6] 1 := by decide
example : IsIrreducibleArc (Rlen : Set (List ℕ)) [2, 5] [5, 6] 1 := by decide

/-- **Three overlapping reads.** The read set `{123, 234, 345}`.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(overlap graph and transitive arcs). -/
def L3 : List (List ℕ) := [[1, 2, 3], [2, 3, 4], [3, 4, 5]]

/-- **The three reads as a finite set.**

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 2
(overlap graph and transitive arcs). -/
def R3 : Finset (List ℕ) := {[1, 2, 3], [2, 3, 4], [3, 4, 5]}

example : IsTransitiveArc (R3 : Set (List ℕ)) [1, 2, 3] [3, 4, 5] 1 := by decide
example : IsIrreducibleArc (R3 : Set (List ℕ)) [1, 2, 3] [2, 3, 4] 2 := by decide
example : IsIrreducibleArc (R3 : Set (List ℕ)) [2, 3, 4] [3, 4, 5] 2 := by decide

-- The three characterizations agree on the five reads.
example : IsReducible (R5 : Set (List ℕ)) r1 r4 2 :=
  ((isTransitiveArc_iff R5_substringFree).1).1 (by decide)
example : IsStringArc (R5 : Set (List ℕ)) r5 r1 1 :=
  ((isTransitiveArc_iff R5_substringFree).2.2).1 (by decide)

-- The detour `r1 → r3 → r4` spells the assembly of `(r1, r4, 2)`.
example : IsSPM (R5 : Set (List ℕ)) r1 r3 4 ∧
    r1 ++ r3.drop 4 ++ r4.drop 5 = r1 ++ r4.drop 2 :=
  isSPM_and_assembly_eq_of_suffix (r₂ := r3) (r₃ := r4) (ℓ := 2) (ℓ' := 5) R5_substringFree
    (by decide) (by decide) (by decide) (by decide)
example : r1 ++ r3.drop 4 ++ r4.drop 5 = [1, 1, 2, 3, 0, 1, 0, 3, 2, 3, 0, 2] := by decide

-- The transitivity test on `(r1, r4, 2)`: `r1 = ccg·ta·ca`, `r4 = ca·tgt·ag`, `r3 = ta·ca·tgt`.
example : ∃ α γ δ η : List ℕ, α ≠ [] ∧ γ ≠ [] ∧ δ ≠ [] ∧ η ≠ [] ∧
    r1 = γ ++ α ++ [1, 0] ∧ r4 = [1, 0] ++ δ ++ η ∧ α ++ [1, 0] ++ δ ∈ (R5 : Set (List ℕ)) ∧
    IsIrreducibleArc (R5 : Set (List ℕ)) (α ++ [1, 0] ++ δ) r4 ([1, 0] ++ δ).length ∧
    ∀ X ⊆ readsWithPrefix (R5 : Set (List ℕ)) ([1, 0] ++ δ),
      (r4 ∈ X → (α ++ [1, 0] ++ δ, r4) ∈ arcSet (R5 : Set (List ℕ)) α ([1, 0] ++ δ) X) ∧
      (IsCorrectArcSet (R5 : Set (List ℕ)) α ([1, 0] ++ δ) X → r4 ∈ X) :=
  (isTransitiveArc_iff_exists_irreducible R5_substringFree (β := [1, 0]) (by decide)
    (by decide)).1 (by decide)
example : [3, 0] ++ [1, 0] ++ [3, 2, 3] = r3 := rfl
example : ¬IsTransitiveArc (R5 : Set (List ℕ)) r3 r4 [1, 0, 3, 2, 3].length := by decide

/-! ### Arc-sets and their correctness -/

/-- **Destination set of reads.** A finite set of reads seen as a set.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Definition 1 (destination sets). -/
local notation "dst" X => ((X : Finset (List ℕ)) : Set (List ℕ))

-- `ARC(cg, cgtaca, {r3})` holds `(r1, r3)` and `(r2, r3)`.
example : (r1, r3) ∈ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0] (dst {r3}) := by decide
example : (r2, r3) ∈ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0] (dst {r3}) := by decide
example : (r3, r3) ∉ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0] (dst {r3}) := by decide
example : (r1, r3) ∉ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0] (dst {r4}) := by decide
example : (r1, r3) ∉ arcSet (R5 : Set (List ℕ)) [2, 2] [3, 0, 1, 0] (dst {r3}) := by decide
example : (r1, r4) ∉ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0] (dst {r4}) := by decide
example : (r1, r3) ∉ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 1] (dst {r3}) := by decide
-- `ac` occurs in `r1`, but not as a suffix.
example : (r1, r4) ∉ arcSet (R5 : Set (List ℕ)) [0] [1] (dst {r4}) := by decide
example : ([0, 1, 2, 3, 0, 1, 0], r3) ∉ arcSet (R5 : Set (List ℕ)) [1, 2] [3, 0, 1, 0]
    (dst {r3}) := by
  decide
-- `ARC(ta, tacatgt, X)` is correct exactly when `X` holds both `r4` and `r5`.
example : IsCorrectArcSet (R5 : Set (List ℕ)) [3, 0] [1, 0, 3, 2, 3] (dst {r4, r5}) := by decide
example : ¬IsCorrectArcSet (R5 : Set (List ℕ)) [3, 0] [1, 0, 3, 2, 3] (dst {r4}) := by decide
example : ¬IsCorrectArcSet (R5 : Set (List ℕ)) [3, 0] [1, 0, 3, 2, 3] (dst ∅) := by decide
-- `ARC(ta, taca, ∅)`: every arc with overlap `ca` and extension ending in `ta` is transitive.
example : IsCorrectArcSet (R5 : Set (List ℕ)) [3, 0] [1, 0] (dst ∅) := by decide
example : IsCorrectArcSet (R5 : Set (List ℕ)) [] [1, 0] (dst {r4, r5}) := by decide
example : IsCorrectArcSet (R5 : Set (List ℕ)) [] [1, 0] (dst ∅) := by decide
example : ¬IsCorrectArcSet (R5 : Set (List ℕ)) [] [1, 0, 3, 2, 3] (dst {r4}) := by decide
example : ¬IsCorrectArcSet (R5 : Set (List ℕ)) [] [3, 0, 1, 0] (dst ∅) := by decide
-- No read ends with `ac`, although `r5` ends with `c` and has irreducible arcs with overlap `c`.
example : IsCorrectArcSet (R5 : Set (List ℕ)) [0] [1] (dst ∅) := by decide
-- A correct arc-set may hold reads that receive no irreducible arc.
example : IsCorrectArcSet (R5 : Set (List ℕ)) [] [3, 0, 1, 0] (dst {r3, r4}) := by decide

/-! ### Potential overlaps -/

example : IsPotentialOverlap (R5 : Set (List ℕ)) [3, 2, 3] := by decide
example : IsPotentialOverlap (R5 : Set (List ℕ)) [1, 0, 3, 2, 3] := by decide
example : IsPotentialOverlap (R5 : Set (List ℕ)) [0] := by decide
-- `ag` is a proper suffix of `r4` but occurs only as a suffix.
example : ¬IsPotentialOverlap (R5 : Set (List ℕ)) [0, 2] := by decide
example : ¬IsPotentialOverlap (R5 : Set (List ℕ)) r1 := by decide
example : ¬IsPotentialOverlap (R5 : Set (List ℕ)) [] := by decide
example : ¬IsPotentialOverlap (R5 : Set (List ℕ)) [4] := by decide
-- Suffixes of the overlap `taca` of `(r1, r3, 4)`.
example : IsPotentialOverlap (R5 : Set (List ℕ)) [0, 1, 0] :=
  isPotentialOverlap_of_suffix (t := r3) (by decide : IsSPM (R5 : Set (List ℕ)) r1 r3 4)
    (by decide) (by decide)

/-! ### The FSG algorithm on queries computed from the reads -/

/-- **Constant string queries.** Every count is `k` and every read list is `[0]`; they answer for
no read set when `k > 0`, and check the positivity clause of the terminal test and the extension
of clusters on their own.

Source: P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String
Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3,
Algorithm 2 (terminal test and extended clusters). -/
def constQueries (k : ℕ) : Queries ℕ ℕ where
  suff _ := k
  pref _ := k
  substr _ := k
  listpref _ := [0]

-- The terminal test `substr(w) = pref(w) = suff(w) > 0`.
example : isTerminal (listQueries L5) r1 = true := by decide
example : isTerminal (listQueries L5) [1, 0] = false := by decide
example : isTerminal (listQueries L5) [4] = false := by decide
example : isTerminal (constQueries 1) [5] = true := by decide
example : isTerminal (constQueries 0) [5] = false := by decide
-- `substr(w) = pref(w) > 0` alone is not terminal: `pref(w) = suff(w)` is also needed.
example : isTerminal { constQueries 2 with suff := fun _ => 1 } [5] = false := by decide
-- A terminal arc-set never goes to an extended cluster, even when `suff(cαβ) > 0`.
example : extendCluster (constQueries 1) [] [([5], [0])] 2 = [] := by decide
example : extendCluster (constQueries 0) [] [([5], [0])] 2 = [] := by decide
example : terminalDestinations (constQueries 1) [] [([5], [0]), ([6], [3])] = [0, 3] := by decide
example : terminalArcs (constQueries 1) [7] [([5], [2])] = [(0, 2, 1)] := by decide

example : (occurrences [0] r3).length = 2 := by decide
example : (occurrences [] r1).length = 8 := by decide
example : (occurrences [3, 2] r4).length = 1 := by decide

example : (potentialOverlaps (listQueries L5) G4 7).length = 12 := by decide
example : (potentialOverlaps (listQueries L5) G4 7).Perm
    [[0], [1], [2], [3], [1, 0], [1, 1], [2, 3], [0, 1, 0], [3, 2, 3], [0, 3, 2, 3], [3, 0, 1, 0],
      [1, 0, 3, 2, 3]] := by
  decide
example : ((basicArcSets (listQueries L5) G4 7).map Prod.fst).Perm
    [[1], [3], [1, 0], [1, 1], [3, 0, 1, 0], [1, 0, 3, 2, 3]] := by
  decide
example : (basicArcSets (listQueries L5) G4 7).map Prod.snd =
    (basicArcSets (listQueries L5) G4 7).map (fun a => L5.filter fun r => decide (a.1 <+: r)) := by
  decide
example : (fsg (listQueries L5) G4 7).Nodup := by decide
example : (fsg (listQueries L5) G4 7).Perm SG5 := by decide
example : ((fsgClusters (listQueries L5) G4 7).map fun p => p.2.length).sum = 35 := by decide
example : (fsgClusters (listQueries L5) G4 7).length = 27 := by decide
example : (((fsgClusters (listQueries L5) G4 7).filter
    (arcInCluster id r1 r3 4)).map Prod.fst).Perm [[1, 1, 2], [1, 2], [2], []] := by
  decide
example : (((fsgClusters (listQueries L5) G4 7).filter
    (arcInCluster id r5 r1 1)).map Prod.fst).Perm (r5.rdrop 1).tails := by
  decide
example : ((fsgClusters (listQueries L5) G4 7).filter (arcInCluster id r5 r1 1)).length = 7 := by
  decide
-- A transitive arc is in no cluster as an arc of its destination's arc-set after `C(ta)`.
example : (((fsgClusters (listQueries L5) G4 7).filter
    (arcInCluster id r1 r4 2)).map Prod.fst).Perm [[], [0], [3, 0]] := by
  decide
-- Too little fuel, and a missing letter.
example : (fsg (listQueries L5) G4 4).Perm [(r1, r3, 4), (r2, r3, 4)] := by decide
example : (fsg (listQueries L5) G4 6).Perm
    [(r1, r3, 4), (r2, r3, 4), (r3, r4, 5), (r3, r5, 5), (r5, r1, 2)] := by
  decide
example : fsg (listQueries L5) [0, 1, 3] 7 = [] := by decide
-- Three reads.
example : (fsg (listQueries L3) [1, 2, 3, 4, 5] 3).Perm
    [([1, 2, 3], [2, 3, 4], 2), ([2, 3, 4], [3, 4, 5], 2)] := by
  decide
example : (potentialOverlaps (listQueries L3) [1, 2, 3, 4, 5] 3).Perm
    [[3], [4], [2, 3], [3, 4]] := by
  decide
example : ((fsgClusters (listQueries L3) [1, 2, 3, 4, 5] 3).map fun p => p.2.length).sum = 7 := by
  decide
example : fsgClusters (listQueries L3) [1, 2, 3, 4, 5] 3 =
    [([], [([3], [[3, 4, 5]]), ([2, 3], [[2, 3, 4]]), ([3, 4], [[3, 4, 5]])]),
      ([1], [([2, 3], [[2, 3, 4]])]), ([2], [([3], [[3, 4, 5]]), ([3, 4], [[3, 4, 5]])]),
      ([1, 2], [([3], [])])] := by
  decide

example : arcInCluster id r1 r3 4 ([1, 2], [([3, 0, 1, 0], [r3])]) = true := by decide
example : arcInCluster id r1 r3 4 ([1, 2], [([3, 0, 1, 0], [r4])]) = false := by decide
example : arcInCluster id r1 r3 4 ([2, 2], [([3, 0, 1, 0], [r3])]) = false := by decide
example : arcInCluster id r1 r3 4 ([1, 2], [([3, 0, 1], [r3])]) = false := by decide
example : arcInCluster id r1 r3 4 ([1, 2], [([0, 1, 0], [r3])]) = false := by decide
-- `taca` is no prefix of `r4`, although `r4` is in the destination set.
example : arcInCluster id r1 r4 4 ([1, 2], [([3, 0, 1, 0], [r4])]) = false := by decide

-- The correctness theorem applies to the five reads.
example : ((fsg (listQueries L5) G4 7).map fun e => (id e.1, id e.2.1, e.2.2)).Nodup ∧
    ∀ r t ℓ, (r, t, ℓ) ∈ (fsg (listQueries L5) G4 7).map (fun e => (id e.1, id e.2.1, e.2.2)) ↔
      IsIrreducibleArc {r | r ∈ L5} r t ℓ :=
  fsg_spec (listQueries_isFaithful L5) L5_nodup L5_substringFree (by decide)
    (by decide) (by decide)

example : (potentialOverlaps (listQueries L5) G4 7).length ≤ L5.length * (7 - 1) :=
  (potentialOverlaps_spec' (listQueries_isFaithful L5) L5_nodup L5_substringFree
    (by decide) (by decide) (by decide)).2.2

example : ((fsgClusters (listQueries L5) G4 7).map fun p => p.2.length).sum ≤
    L5.length * (7 * 7) :=
  sum_length_fsgClusters_le (listQueries_isFaithful L5) L5_nodup L5_substringFree
    (by decide) (by decide) (by decide)

/-! ### The FM-index -/

example : collectionText [[1, 2], [3]] = [⊥, ((1 : ℕ) : WithBot ℕ), ((2 : ℕ) : WithBot ℕ), ⊥,
    ((3 : ℕ) : WithBot ℕ), ⊥] := rfl
example : collectionText ([] : List (List ℕ)) = [⊥] := rfl

-- `⊥123⊥234⊥345⊥` followed by the sentinel sorts as rows 13, 12, 0, 4, 8, 1, 2, 5, 3, 6, 9, 7,
-- 10, 11 (text positions), computed independently; rows 2, 3, 4 start the three reads.
private theorem sortedRotations_L3 : sortedRotations (collectionText L3) =
    [13, 12, 0, 4, 8, 1, 2, 5, 3, 6, 9, 7, 10, 11] := by
  have hinj : ∀ a ∈ List.range 14, ∀ b ∈ List.range 14,
      (withSentinel (collectionText L3)).rotate a = (withSentinel (collectionText L3)).rotate b →
        a = b := by
    decide
  refine List.Perm.eq_of_pairwise ?_ (pairwise_sortedRotations _) ?_
    ((List.mergeSort_perm _ _).trans (by decide))
  · intro a b ha hb h1 h2
    have hlit : ∀ b ∈ [13, 12, 0, 4, 8, 1, 2, 5, 3, 6, 9, 7, 10, 11], b ∈ List.range 14 := by
      decide
    exact hinj a ((List.mergeSort_perm _ _).subset ha) b (hlit b hb) (le_antisymm h1 h2)
  · decide

example : collectionText L3 = [⊥, ((1 : ℕ) : WithBot ℕ), ((2 : ℕ) : WithBot ℕ),
    ((3 : ℕ) : WithBot ℕ), ⊥, ((2 : ℕ) : WithBot ℕ), ((3 : ℕ) : WithBot ℕ),
    ((4 : ℕ) : WithBot ℕ), ⊥, ((3 : ℕ) : WithBot ℕ), ((4 : ℕ) : WithBot ℕ),
    ((5 : ℕ) : WithBot ℕ), ⊥] := rfl
example : untilBot [((1 : ℕ) : WithBot ℕ), ((2 : ℕ) : WithBot ℕ), ⊥, ((3 : ℕ) : WithBot ℕ)] =
    [1, 2] := rfl
example : untilBot ([⊥, ((3 : ℕ) : WithBot ℕ)] : List (WithBot ℕ)) = [] := rfl
example : untilBot [((1 : ℕ) : WithBot ℕ), ((2 : ℕ) : WithBot ℕ)] = [1, 2] := rfl
example : (List.range 14).map (fun i => rowRead L3 i) =
    [[], [], [1, 2, 3], [2, 3, 4], [3, 4, 5], [2, 3], [3], [3, 4], [], [4], [4, 5], [], [5],
      []] := by
  simp only [rowRead, sortedRotations_L3]
  decide

-- The queries from the FM-index count as the queries from the reads do.
example : [[3], [2, 3], [3, 4], [4], [4, 5], [1], [2, 3, 4], [5, 1], [6]].all (fun ω =>
    (fmQueries (bwt (collectionText L3))).suff ω == (listQueries L3).suff ω &&
    (fmQueries (bwt (collectionText L3))).pref ω == (listQueries L3).pref ω &&
    (fmQueries (bwt (collectionText L3))).substr ω == (listQueries L3).substr ω) = true := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).substr [3] = 3 := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).pref [3] = 1 := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).suff [3] = 1 := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).suff [4, 5] = 1 := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).pref [4] = 0 := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).listpref [2] = [3] := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).listpref [3, 4] = [4] := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fmQueries (bwt (collectionText L3))).listpref [4] = [] := by
  simp only [bwt, sortedRotations_L3]
  decide
-- FSG on the FM-index: rows 2 → 3 and 3 → 4, that is `123 → 234` and `234 → 345`.
example : (fsg (fmQueries (bwt (collectionText L3))) [1, 2, 3, 4, 5] 3).Perm
    [(2, 3, 2), (3, 4, 2)] := by
  simp only [bwt, sortedRotations_L3]
  decide
example : (fsg (fmQueries (bwt (collectionText L3))) [1, 2, 3, 4, 5] 3).map
    (fun e => (rowRead L3 e.1, rowRead L3 e.2.1, e.2.2)) |>.Perm
      [([1, 2, 3], [2, 3, 4], 2), ([2, 3, 4], [3, 4, 5], 2)] := by
  simp only [bwt, rowRead, sortedRotations_L3]
  decide

theorem L3_nodup : L3.Nodup := by decide

theorem L3_substringFree : SubstringFree {r | r ∈ L3} := by
  have : ∀ r ∈ L3, ∀ s ∈ L3, r <:+: s → r = s := by decide
  exact this

example : ((fsg (fmQueries (bwt (collectionText L3))) [1, 2, 3, 4, 5] 3).map
      fun e => (rowRead L3 e.1, rowRead L3 e.2.1, e.2.2)).Nodup ∧
    ∀ r t ℓ, (r, t, ℓ) ∈ (fsg (fmQueries (bwt (collectionText L3))) [1, 2, 3, 4, 5] 3).map
      (fun e => (rowRead L3 e.1, rowRead L3 e.2.1, e.2.2)) ↔
        IsIrreducibleArc {r | r ∈ L3} r t ℓ :=
  fsg_fmQueries_spec L3_nodup L3_substringFree (by decide) (by decide) (by decide)

-- The FM-index statement applies to the five reads.
example : ((fsg (fmQueries (bwt (collectionText L5))) G4 7).map
      fun e => (rowRead L5 e.1, rowRead L5 e.2.1, e.2.2)).Nodup ∧
    ∀ r t ℓ, (r, t, ℓ) ∈ (fsg (fmQueries (bwt (collectionText L5))) G4 7).map
      (fun e => (rowRead L5 e.1, rowRead L5 e.2.1, e.2.2)) ↔
        IsIrreducibleArc {r | r ∈ L5} r t ℓ :=
  fsg_fmQueries_spec L5_nodup L5_substringFree (by decide) (by decide) (by decide)

example : IsFaithful (fmQueries (bwt (collectionText L5))) L5 (rowRead L5) :=
  fmQueries_isFaithful L5_nodup

example {r t : List ℕ} {ℓ : ℕ} (h : IsIrreducibleArc {r | r ∈ L5} r t ℓ) :
    (((fsgClusters (listQueries L5) G4 7).filter (arcInCluster id r t ℓ)).map Prod.fst).length =
      (r.rdrop ℓ).length + 1 :=
  (fsgClusters_perm_tails (listQueries_isFaithful L5) L5_nodup L5_substringFree
    (by decide) (by decide) (by decide) h).2

example : {w | ∃ x y p, IsPath (IsIrreducibleArc (R5 : Set (List ℕ))) x y p ∧
      w = x ++ (p.map rightExtension).flatten} =
    {w | ∃ x y p, IsPath (IsSPM (R5 : Set (List ℕ))) x y p ∧
      w = x ++ (p.map rightExtension).flatten} :=
  setOf_assembly_isIrreducibleArc_eq R5_substringFree

end CSLibExtTest.Bioinformatics.Assembly.FMIndexStringGraph
