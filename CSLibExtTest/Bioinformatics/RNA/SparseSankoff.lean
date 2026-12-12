/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.SparseSankoff

/-!
# Tests for ensemble-sparsified Sankoff alignment

* Fixtures: `A = GGAAACC` with a five-structure ensemble `EA` (weights `1, 2, 3, 4, 6`) and
  `B = GGAACC` with a three-structure ensemble `EB` (weights `1, 2, 5`), `G–C` pairs and minimum
  hairpin `2`; `EC` (two stems sharing a left end) and `E₀` (total weight `0`).
* Loops: parents of positions in nested pairs and in the external loop, the bridge to
  `Zuker.branches`, and the literal reading of `InLoop` outside secondary structures.
* Probabilities: base-pair, unpaired-in-loop and pair-in-loop probabilities, and the disjoint loop
  events of one position, which here sum to `1`.
* Candidates and Definition 3: candidate sets, pairs ending at a position, represented positions
  (never the ends of the closing pair, even at `θ₂ = 0`), and the counting bounds.
* Definitions 1 and 2: alignments, structure alignment triples (covered pairs, deleted and
  inserted `2`-loops, external pairs, multiloops), and sparse triples with (C1), (C2) and (C3)
  failing in turn in each sequence.
* The loop matrix: a `5 × 5` table, predecessors and Lemma 1 at one entry; the sparsified matrix
  of `(0, 6)` and `(0, 5)` at two threshold settings, single entries isolating each gate, a
  pair-match score that reads all four ends of the matched pairs, and Lemma 1 at one entry.
* Counts: `entryCount` and `caseCount` at three threshold settings, and the quadratic bounds.
* Ensembles: product weights (McCaskill base-pair probabilities) and the Boltzmann ensemble of a
  loop energy model (support, weight at `RT = 1` and `RT = 2`, and normalization).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.RNA.SparseSankoff

open Finset
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.Zuker
open Cslib.Bioinformatics.RNA.PartitionFunction (CanPair mem_structures)

/-- RNA bases. -/
inductive Base
  | A | C | G | U
  deriving DecidableEq, Repr

open Base

/-- `G–C` complementarity. -/
def gc : Base → Base → Bool
  | G, C | C, G => true
  | _, _ => false

/-- Complementarity as a relation. -/
abbrev gcP (a b : Base) : Prop := gc a b = true

/-- The sequence `A = GGAAACC`. -/
def sA : List Base := [G, G, A, A, A, C, C]

/-- The sequence `B = GGAACC`. -/
def sB : List Base := [G, G, A, A, C, C]

/-- The stem `(0, 6)`. -/
def P₁ : Finset (ℕ × ℕ) := {(0, 6)}
/-- The stem `(0, 6)` enclosing `(1, 5)`. -/
def P₂ : Finset (ℕ × ℕ) := {(0, 6), (1, 5)}
/-- The pair `(1, 5)`. -/
def P₃ : Finset (ℕ × ℕ) := {(1, 5)}
/-- The pair `(0, 5)`. -/
def P₄ : Finset (ℕ × ℕ) := {(0, 5)}

/-- The five structures of `EA` are secondary structures of `A`. -/
theorem isStructure_of_mem (P : Finset (ℕ × ℕ)) (hP : P ∈ ({∅, P₁, P₂, P₃, P₄} :
    Finset (Finset (ℕ × ℕ)))) : IsStructure gcP 2 sA P := by
  simp only [mem_insert, mem_singleton] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide,
    by change ∀ p ∈ (_ : Finset (ℕ × ℕ)), CanPair gcP sA p.1 p.2; decide, by decide, by decide⟩

/-- Weights `1, 2, 3, 4, 6` on `∅, P₁, P₂, P₃, P₄` (total `16`). -/
def wA (P : Finset (ℕ × ℕ)) : ℚ :=
  if P = P₁ then 2 else if P = P₂ then 3 else if P = P₃ then 4 else if P = P₄ then 6 else 1

/-- A five-structure ensemble of `A`. -/
def EA : Ensemble gcP 2 sA ℚ where
  support := {∅, P₁, P₂, P₃, P₄}
  weight := wA
  isStructure := isStructure_of_mem
  weight_nonneg P _ := by unfold wA; split_ifs <;> norm_num

/-- Weights `1, 2, 5` on `∅`, `{(0, 5)}` and `{(0, 5), (1, 4)}` (total `8`). -/
def wB (P : Finset (ℕ × ℕ)) : ℚ :=
  if P = {(0, 5)} then 2 else if P = {(0, 5), (1, 4)} then 5 else 1

/-- A three-structure ensemble of `B`. -/
def EB : Ensemble gcP 2 sB ℚ where
  support := {∅, {(0, 5)}, {(0, 5), (1, 4)}}
  weight := wB
  isStructure P hP := by
    simp only [mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    all_goals exact ⟨by decide,
      by change ∀ p ∈ (_ : Finset (ℕ × ℕ)), CanPair gcP sB p.1 p.2; decide, by decide, by decide⟩
  weight_nonneg P _ := by unfold wB; split_ifs <;> norm_num

/-! ### Loops -/

example : Unpaired P₂ 3 := by decide
example : ¬ Unpaired P₂ 5 := by decide
example : ¬ Unpaired P₂ 6 := by decide
example : InLoop P₂ (some (1, 5)) 3 := by decide
example : ¬ InLoop P₂ (some (0, 6)) 3 := by decide
example : InLoop P₂ (some (0, 6)) 1 := by decide
example : InLoop P₂ (some (0, 6)) 5 := by decide
example : ¬ InLoop P₂ (some (0, 6)) 0 := by decide
example : ¬ InLoop P₂ (some (0, 6)) 6 := by decide
example : ¬ InLoop P₃ (some (0, 6)) 3 := by decide
example : InLoop P₃ none 0 := by decide
example : InLoop P₃ none 6 := by decide
example : ¬ InLoop P₃ none 2 := by decide
example : InLoop P₃ none 1 := by decide
example : InLoop P₃ none 5 := by decide

-- Outside secondary structures (pairs sharing an end, or crossing), `InLoop` still reads
-- literally: a pair excludes `k` from the loop of `p` only if it lies strictly inside `p`.
example : InLoop {(0, 6), (0, 4)} (some (0, 6)) 2 := by decide
example : InLoop {(0, 6), (2, 6)} (some (0, 6)) 3 := by decide
example : InLoop {(0, 6), (2, 8)} (some (0, 6)) 3 := by decide

example : (1, 5) ∈ branches P₂ (0, 6) :=
  (inLoop_fst_iff_mem_branches (isStructure_of_mem P₂ (by decide)) (by decide) (by decide)).mp
    (by decide)
example : (0, 6) ∈ exteriorBranches P₂ :=
  (inLoop_none_fst_iff_mem_exteriorBranches (isStructure_of_mem P₂ (by decide))
    (by decide)).mp (by decide)

/-! ### Probabilities -/

example : EA.pairProb (0, 6) = 5 / 16 := by decide +kernel
example : EA.pairProb (1, 5) = 7 / 16 := by decide +kernel
example : EA.pairProb (0, 5) = 6 / 16 := by decide +kernel
example : EA.pairProb (2, 4) = 0 := by decide +kernel
example : EA.unpairedProb (some (0, 6)) 3 = 2 / 16 := by decide +kernel
example : EA.unpairedProb (some (0, 6)) 1 = 2 / 16 := by decide +kernel
example : EA.unpairedProb (some (1, 5)) 3 = 7 / 16 := by decide +kernel
example : EA.unpairedProb (some (0, 5)) 3 = 6 / 16 := by decide +kernel
example : EA.unpairedProb none 3 = 1 / 16 := by decide +kernel
example : EA.unpairedProb none 6 = 11 / 16 := by decide +kernel
example : EA.unpairedProb none 0 = 5 / 16 := by decide +kernel
example : EA.innerProb (some (0, 6)) (1, 5) = 3 / 16 := by decide +kernel
example : EA.innerProb none (1, 5) = 4 / 16 := by decide +kernel
example : EA.innerProb none (0, 6) = 5 / 16 := by decide +kernel
example : EA.innerProb none (0, 5) = 6 / 16 := by decide +kernel
example : EB.pairProb (0, 5) = 7 / 8 := by decide +kernel
example : EB.pairProb (1, 4) = 5 / 8 := by decide +kernel
example : EB.innerProb (some (0, 5)) (1, 4) = 5 / 8 := by decide +kernel
example : EB.unpairedProb (some (0, 5)) 2 = 2 / 8 := by decide +kernel
example : EB.unpairedProb (some (1, 4)) 2 = 5 / 8 := by decide +kernel
example : EB.unpairedProb none 2 = 1 / 8 := by decide +kernel

/-! ### Candidates and represented positions -/

example : EA.candidates (1 / 4) = {(0, 5), (0, 6), (1, 5)} := by decide +kernel
example : EA.candidates (3 / 8) = {(0, 5), (1, 5)} := by decide +kernel
-- At `θ₁ = 0` every pair `(i, j)` of positions with `i < j` is a candidate.
example : (EA.candidates 0).card = 21 := by decide +kernel
example : EB.candidates (1 / 4) = {(0, 5), (1, 4)} := by decide +kernel
example : EB.candidates (3 / 4) = {(0, 5)} := by decide +kernel
example : EA.endsAt (1 / 4) 5 = {(0, 5), (1, 5)} := by decide +kernel
example : EA.endsAt (1 / 4) 6 = {(0, 6)} := by decide +kernel
example : EA.endsAt (3 / 8) 6 = ∅ := by decide +kernel

example : EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (0, 6) 5 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (0, 6) 4 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 4) (3 / 8) (1 / 4) (0, 6) 5 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 2) (3 / 8) (1 / 8) (0, 6) 5 := by decide +kernel
example : EA.IsRepresented (1 / 4) (1 / 8) (1 / 8) (0, 6) 4 := by decide +kernel
example : EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (1, 5) 3 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (1, 5) 5 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (1, 5) 1 := by decide +kernel
-- The ends of the closing pair are never represented, even at `θ₂ = 0`.
example : ¬ EA.IsRepresented (1 / 4) 0 (1 / 8) (0, 6) 0 := by decide +kernel
example : ¬ EA.IsRepresented (1 / 4) 0 (1 / 8) (0, 6) 6 := by decide +kernel
example : EA.IsRepresented (1 / 4) 0 (1 / 8) (0, 6) 1 := by decide +kernel
-- At equality: `(1, 5)` lies in the loop of `(0, 6)` with probability exactly `3 / 16`.
example : EA.IsRepresented (1 / 4) (3 / 8) (3 / 16) (0, 6) 5 := by decide +kernel

/-- Two structures of weight `1`: the stems `(0, 6)` and `(0, 5)`. -/
def EC : Ensemble gcP 2 sA ℚ where
  support := {P₁, P₄}
  weight _ := 1
  isStructure P hP := isStructure_of_mem P (by
    simp only [mem_insert, mem_singleton] at hP ⊢
    rcases hP with rfl | rfl <;> simp)
  weight_nonneg _ _ := zero_le_one

-- The candidate `(0, 5)` shares its left end with `(0, 6)`, so it does not represent `5` for
-- `(0, 6)`, even at `θ₃ = 0`.
example : EC.candidates (1 / 4) = {(0, 5), (0, 6)} := by decide +kernel
example : ¬ EC.IsRepresented (1 / 4) 1 0 (0, 6) 5 := by decide +kernel

example : EA.representedSet (1 / 4) (3 / 8) (1 / 8) (0, 6) = {5} := by decide +kernel
example : EA.representedSet (1 / 4) (1 / 8) (1 / 8) (0, 6) = {1, 2, 3, 4, 5} := by decide +kernel
example : EA.representedSet (1 / 4) (3 / 8) (1 / 8) (0, 5) = {1, 2, 3, 4} := by decide +kernel
example : EA.representedSet (1 / 4) (3 / 8) (1 / 8) (1, 5) = {2, 3, 4} := by decide +kernel
example : EB.representedSet (1 / 4) (3 / 8) (1 / 8) (0, 5) = {4} := by decide +kernel
example : EB.representedSet (1 / 4) (3 / 8) (1 / 8) (1, 4) = {2, 3} := by decide +kernel

-- The counting bounds at these thresholds: two candidates end at `5`, position `5` is
-- represented for one candidate and position `4` for two, and there are three candidates.
example : ((EA.endsAt (1 / 4) 5).card : ℚ) * (1 / 4) ≤ 1 := EA.card_endsAt_mul_le_one _ _
example : (((EA.candidates (1 / 4)).filter fun a => a.1 = 0).card : ℚ) * (1 / 4) ≤ 1 :=
  EA.card_filter_fst_mul_le_one _ _
example : ((EA.candidates (1 / 4)).filter fun a => EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) a 4) =
    {(0, 5), (1, 5)} := by decide +kernel
example : (((EA.candidates (1 / 4)).filter fun a =>
    EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) a 4).card : ℚ) * min (3 / 8) (1 / 8) ≤ 1 :=
  EA.card_represented_mul_le_one _ _ _ _
example : ∑ a ∈ EA.candidates (1 / 4), (EA.representedSet (1 / 4) (3 / 8) (1 / 8) a).card = 8 := by
  decide +kernel
example : (∑ a ∈ EA.candidates (1 / 4), ((EA.representedSet (1 / 4) (3 / 8) (1 / 8) a).card : ℚ)) *
    min (3 / 8) (1 / 8) ≤ sA.length := EA.sum_card_representedSet_mul_le _ _ _
example : ((EA.candidates (1 / 4)).card : ℚ) * (1 / 4) ≤ sA.length := EA.card_candidates_mul_le _

-- The disjoint loop events of position `5` exhaust the ensemble: `5` is unpaired in the external
-- loop or in the loop of `(0, 6)`, or ends `(1, 5)` or `(0, 5)` in one of these loops.
example : EA.unpairedProb none 5 + EA.unpairedProb (some (0, 6)) 5 + EA.innerProb none (1, 5) +
    EA.innerProb none (0, 5) + EA.innerProb (some (0, 6)) (1, 5) = 1 := by decide +kernel

/-! ### Structure alignment triples -/

/-- The structure `T = {(0, 5), (1, 4)}` of `B`. -/
def T₂ : Finset (ℕ × ℕ) := {(0, 5), (1, 4)}

/-- An alignment matching `(0, 6)` with `(0, 5)` and `(1, 5)` with `(1, 4)`, and the unpaired
bases `3` and `2`. -/
def Al₁ : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (3, 2), (5, 4), (6, 5)}

/-- An alignment that deletes the `2`-loop closed by `(0, 6)` (positions `1` and `5`). -/
def Al₂ : Finset (ℕ × ℕ) := {(0, 0), (3, 2), (6, 5)}

/-- `Al₂` with the base `1` of the deleted loop matched. -/
def Al₃ : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (3, 2), (6, 5)}

example : IsAlignment 7 6 Al₁ := by decide
example : ¬ IsAlignment 7 5 Al₁ := by decide
example : ¬ IsAlignment 6 6 Al₁ := by decide
example : ¬ IsAlignment 7 6 {(0, 1), (1, 0)} := by decide
example : ¬ IsAlignment 7 6 {(0, 1), (0, 2)} := by decide
example : ¬ IsAlignment 7 6 {(1, 0), (2, 0)} := by decide

/-- `T₂` is a secondary structure of `B`. -/
theorem isStructure_T₂ : IsStructure gcP 2 sB T₂ :=
  ⟨by decide, by change ∀ p ∈ (_ : Finset (ℕ × ℕ)), CanPair gcP sB p.1 p.2; decide, by decide,
    by decide⟩

/-- `{(0, 5)}` is a secondary structure of `B`. -/
theorem isStructure_T₁ : IsStructure gcP 2 sB {(0, 5)} :=
  ⟨by decide, by change ∀ p ∈ (_ : Finset (ℕ × ℕ)), CanPair gcP sB p.1 p.2; decide, by decide,
    by decide⟩

/-- `(P₂, T₂, Al₁)` is a structure alignment triple: every pair is covered. -/
theorem isTriple₁ : IsTriple gcP 2 sA gcP 2 sB P₂ T₂ Al₁ where
  structureA := isStructure_of_mem P₂ (by decide)
  structureB := isStructure_T₂
  alignment := by decide
  coverA := by decide
  coverB := by decide

/-- `(P₂, {(0, 5)}, Al₂)` is a structure alignment triple: `(1, 5)` lies in the deleted `2`-loop
of `(0, 6)`. -/
theorem isTriple₂ : IsTriple gcP 2 sA gcP 2 sB P₂ {(0, 5)} Al₂ where
  structureA := isStructure_of_mem P₂ (by decide)
  structureB := isStructure_T₁
  alignment := by decide
  coverA := by decide
  coverB := by decide

example : ¬ IsTriple gcP 2 sA gcP 2 sB P₂ {(0, 5)} Al₃ := fun h => absurd h.coverA (by decide)
example : ¬ IsTriple gcP 2 sA gcP 2 sB P₁ T₂ Al₃ := fun h => absurd h.coverB (by decide)

/-- `(0, 6) ↔ (0, 5)` matched, the `2`-loop of `(0, 5)` in `B` inserted, and the unpaired base
`1` of `A` matched with the base `2` of `B`. -/
theorem isTriple₃ : IsTriple gcP 2 sA gcP 2 sB P₁ T₂ {(0, 0), (1, 2), (6, 5)} where
  structureA := isStructure_of_mem P₁ (by decide)
  structureB := isStructure_T₂
  alignment := by decide
  coverA := by decide
  coverB := by decide

-- External pairs must be covered: the loop of the pseudo pair is never deleted.
example : ¬ IsTriple gcP 2 sA gcP 2 sB P₂ ∅ ∅ := fun h => absurd h.coverA (by decide)
example : ¬ IsTriple gcP 2 sA gcP 2 sB ∅ T₂ ∅ := fun h => absurd h.coverB (by decide)

/-- The sequence `C = GGAAACGAAAACC`. -/
def sC : List Base := [G, G, A, A, A, C, G, A, A, A, A, C, C]

/-- A multiloop: `(0, 12)` closing the two branches `(1, 5)` and `(6, 11)`. -/
def S₃ : Finset (ℕ × ℕ) := {(0, 12), (1, 5), (6, 11)}

-- Only `2`-loops may be deleted or inserted: the multiloop of `S₃` may not.
example : ¬ IsTriple gcP 2 sC gcP 2 sB S₃ {(0, 5)} {(0, 0), (12, 5)} :=
  fun h => absurd h.coverA (by decide)
example : ¬ IsTriple gcP 2 sB gcP 2 sC {(0, 5)} S₃ {(0, 0), (5, 12)} :=
  fun h => absurd h.coverB (by decide)

/-- `(P₂, T₂, Al₁)` is sparse at `θ = (1 / 4, 1 / 4, 1 / 8)`. -/
theorem isSparse₁ : IsSparse EA EB (1 / 4) (1 / 4) (1 / 8) P₂ T₂ Al₁ where
  triple := isTriple₁
  pairA := by decide +kernel
  pairB := by decide +kernel
  matchLoop := by decide +kernel
  innerA := by decide +kernel
  innerB := by decide +kernel

example : ¬ IsSparse EA EB (1 / 4) (1 / 4) (1 / 4) P₂ T₂ Al₁ :=
  fun h => absurd h.innerA (by decide +kernel)
example : ¬ IsSparse EA EB (1 / 3) (1 / 4) (1 / 8) P₂ T₂ Al₁ :=
  fun h => absurd h.pairA (by decide +kernel)
example : ¬ IsSparse EA EB (1 / 4) (1 / 2) (1 / 8) P₂ T₂ Al₁ :=
  fun h => absurd h.matchLoop (by decide +kernel)
example : ¬ IsSparse EA EB (2 / 3) (1 / 4) (1 / 8) P₂ T₂ Al₁ :=
  fun h => absurd h.pairB (by decide +kernel)

/-- The same triple at `θ₂ = 3 / 8`: the base `2` of `B` is unpaired in the loop of `(0, 5)` with
probability only `1 / 4`, but its parent is `(1, 4)`. -/
theorem isSparse₂ : IsSparse EA EB (1 / 4) (3 / 8) (1 / 8) P₂ T₂ Al₁ where
  triple := isTriple₁
  pairA := by decide +kernel
  pairB := by decide +kernel
  matchLoop := by decide +kernel
  innerA := by decide +kernel
  innerB := by decide +kernel

/-- `Al₁` with the sequences exchanged. -/
def Al₁' : Finset (ℕ × ℕ) := {(0, 0), (1, 1), (2, 3), (4, 5), (5, 6)}

-- With the roles of the sequences exchanged, (C2) fails in the second sequence (the base `3` of
-- `A` is unpaired in the loop of `(1, 5)` with probability `7 / 16 < 1 / 2`) and (C3) fails in the
-- second sequence (`(1, 5)` lies in the loop of `(0, 6)` with probability `3 / 16 < 1 / 4`).
example : ¬ IsSparse EB EA (1 / 4) (1 / 2) (1 / 8) T₂ P₂ Al₁' :=
  fun h => absurd h.matchLoop (by decide +kernel)
example : ¬ IsSparse EB EA (1 / 4) (1 / 8) (1 / 4) T₂ P₂ Al₁' :=
  fun h => absurd h.innerB (by decide +kernel)

/-- `(T₂, P₂, Al₁')` is a structure alignment triple of `B` and `A`. -/
theorem isTriple₁' : IsTriple gcP 2 sB gcP 2 sA T₂ P₂ Al₁' where
  structureA := isStructure_T₂
  structureB := isStructure_of_mem P₂ (by decide)
  alignment := by decide
  coverA := by decide
  coverB := by decide

-- (C1) at equality: `(0, 6)` has probability exactly `5 / 16`, in either sequence.
example : IsSparse EA EB (5 / 16) (1 / 4) (1 / 8) P₂ T₂ Al₁ where
  triple := isTriple₁
  pairA := by decide +kernel
  pairB := by decide +kernel
  matchLoop := by decide +kernel
  innerA := by decide +kernel
  innerB := by decide +kernel
example : IsSparse EB EA (5 / 16) (1 / 4) (1 / 8) T₂ P₂ Al₁' where
  triple := isTriple₁'
  pairA := by decide +kernel
  pairB := by decide +kernel
  matchLoop := by decide +kernel
  innerA := by decide +kernel
  innerB := by decide +kernel

example : EA.IsRepresented (1 / 4) (1 / 4) (1 / 8) (1, 5) 3 ∧
    EB.IsRepresented (1 / 4) (1 / 4) (1 / 8) (1, 4) 2 :=
  isSparse₁.isRepresented_of_mem (e := (3, 2)) (by decide) (by decide) (by decide) (by decide)
    (by decide)
example : EA.IsRepresented (1 / 4) (1 / 4) (1 / 8) (0, 6) 5 :=
  isSparse₁.isRepresented_snd_left (a := (1, 5)) (by decide) (by decide)
example : EB.IsRepresented (1 / 4) (1 / 4) (1 / 8) (0, 5) 4 :=
  isSparse₁.isRepresented_snd_right (b := (1, 4)) (by decide) (by decide)
example : P₂ ⊆ EA.candidates (1 / 4) := isSparse₁.subset_candidates.1

/-! ### The loop matrix and Lemma 1 -/

/-- Base matches enabled at offsets `(1, 1)` and `(3, 2)`, scoring `4`, and at `(3, 1)`, scoring
`-10` (there the deletion case wins). -/
def diag₀ (x y : ℕ) : Option ℤ :=
  if (x, y) = (1, 1) ∨ (x, y) = (3, 2) then some 4 else
    if (x, y) = (3, 1) then some (-10) else none

/-- Pair matches with right ends at offsets `(3, 3)` (left ends after `(0, 0)`, scoring `7`, and
after `(1, 1)`, scoring `4`) and at `(3, 2)` (left ends after `(1, 0)`, scoring `5`, and after
`(2, 1)`, scoring `7`). -/
def pg₀ (u v x y : ℕ) : Option ℤ :=
  if (u, v, x, y) = (0, 0, 3, 3) then some 7 else
    if (u, v, x, y) = (1, 1, 3, 3) then some 4 else
      if (u, v, x, y) = (1, 0, 3, 2) then some 5 else
        if (u, v, x, y) = (2, 1, 3, 2) then some 7 else none

unseal loopTable in
example : (List.range 5).map (fun x => (List.range 5).map (loopTable (-2) diag₀ pg₀ x)) =
    [[0, -2, -4, -6, -8], [-2, 4, 2, 0, -2], [-4, 2, 0, -2, -4], [-6, 0, 9, 8, 6],
      [-8, -2, 7, 6, 4]] := by decide +kernel

example : predecessor (fun x => x = 1 ∨ x = 3) 4 = 3 := by decide
example : predecessor (fun x => x = 1 ∨ x = 3) 2 = 1 := by decide
example : predecessor (fun x => x = 2) 1 = 0 := by decide
example : predecessor (fun x => x = 1) 3 = 1 := by decide
-- A represented position is its own predecessor.
example : predecessor (fun x => x = 1 ∨ x = 3) 3 = 3 := by decide

-- Lemma 1: rows `1, 3` and columns `1, 2, 3` carry all enabled cases, so the entry `(4, 4)` is
-- the entry `(3, 3)` plus one deletion and one insertion.
example : loopTable (-2 : ℤ) diag₀ pg₀ 4 4 =
    loopTable (-2) diag₀ pg₀ 3 3 + 1 • (-2) + 1 • (-2) := by
  have h := loopTable_eq_predecessor (-2 : ℤ) diag₀ pg₀ (fun x => x = 1 ∨ x = 3)
    (fun y => y = 1 ∨ y = 2 ∨ y = 3)
    (fun x y h => by
      unfold diag₀ at h
      split_ifs at h with h₁ h₂
      · simp only [Prod.mk.injEq] at h₁; omega
      · simp only [Prod.mk.injEq] at h₂; omega
      · simp at h)
    (fun u v x y h => by
      unfold pg₀ at h
      split_ifs at h with h₁ h₂ h₃ h₄
      · simp only [Prod.mk.injEq] at h₁; omega
      · simp only [Prod.mk.injEq] at h₂; omega
      · simp only [Prod.mk.injEq] at h₃; omega
      · simp only [Prod.mk.injEq] at h₄; omega
      · simp at h) 4 4
  simpa [predecessor] using h

/-- Base-match scores `σ i k = i + 2 k`. -/
def σ₀ (i k : ℕ) : ℤ := i + 2 * k

/-- Pair-match scores `10 + a₁.1 + b₁.2`. -/
def score₀ (a₁ b₁ : ℕ × ℕ) : ℤ := 10 + a₁.1 + b₁.2

unseal loopTable in
example : (List.range 7).map (fun x => (List.range 6).map
    (sparseLoopTable EA EB (1 / 4) (3 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) x)) =
    [[0, -1, -2, -3, -4, -5], [-1, -2, -3, -4, -5, -6], [-2, -3, -4, -5, -6, -7],
      [-3, -4, -5, -6, -7, -8], [-4, -5, -6, -7, -8, -9], [-5, -6, -7, -8, 15, 14],
      [-6, -7, -8, -9, 14, 13]] := by decide +kernel

unseal loopTable in
example : (List.range 7).map (fun x => (List.range 6).map
    (sparseLoopTable EA EB (1 / 4) (1 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) x)) =
    [[0, -1, -2, -3, -4, -5], [-1, 3, 4, 5, 6, 5], [-2, 3, 9, 12, 15, 14],
      [-3, 3, 10, 18, 23, 22], [-4, 3, 11, 20, 30, 29], [-5, 3, 12, 22, 33, 32],
      [-6, 2, 11, 21, 32, 31]] := by decide +kernel

example : sparseLoopTable EA EB (1 / 4) (3 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) 6 5 =
    sparseLoopTable EA EB (1 / 4) (3 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) 5 4 + 1 • (-1) +
      1 • (-1) := by
  have h := sparseLoopTable_eq_predecessor EA EB (1 / 4) (3 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6)
    (0, 5) 6 5
  have h6 : predecessor (fun x => EA.IsRepresented (1 / 4) (3 / 8) (1 / 8) (0, 6) ((0, 6).1 + x))
      6 = 5 := by decide +kernel
  have h5 : predecessor (fun y => EB.IsRepresented (1 / 4) (3 / 8) (1 / 8) (0, 5) ((0, 5).1 + y))
      5 = 4 := by decide +kernel
  rw [h, h6, h5]

-- Offsets beyond the loops (`6` for `(0, 6)`, `5` for `(0, 5)`) never match, even at
-- `θ₂ = θ₃ = 0`: the entry `(6, 5)` comes from inside the loops.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) 0 0 σ₀ (-1) score₀ (0, 6) (0, 5) 6 5 = 31 := by
  decide +kernel

-- (C2) holds for the bases of `B` but not for those of `A` (probability `1 / 8 < 1 / 4`): only
-- gaps.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) (1 / 4) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) 3 3 = -6 := by
  decide +kernel

-- (C2) holds for the bases of `A` in the loop of `(1, 5)` but not for those of `B`: only gaps.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) (3 / 8) (1 / 4) σ₀ (-1) score₀ (1, 5) (0, 5) 3 3 = -6 := by
  decide +kernel

-- The candidate `(1, 5)` ends at the end of `(0, 5)`, outside its loop, so it is never matched
-- in the loop of `(0, 5)`, even at `θ₃ = 0`.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) (1 / 2) 0 σ₀ (-1) score₀ (0, 5) (0, 5) 5 4 = -9 := by
  decide +kernel

-- Likewise `(1, 4)` ends at the end of `(0, 4)`.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) (1 / 2) 0 σ₀ (-1) score₀ (0, 6) (0, 4) 5 4 = -9 := by
  decide +kernel

-- At `θ₁ = 1 / 2`, `(1, 5)` (probability `7 / 16`) is no candidate, so it is not matched.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 2) (1 / 2) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) 5 4 = -9 := by
  decide +kernel

-- With the sequences exchanged, `(1, 5)` is no candidate of the second sequence at `θ₁ = 1 / 2`.
unseal loopTable in
example : sparseLoopTable EB EA (1 / 2) (1 / 2) (1 / 8) σ₀ (-1) score₀ (0, 5) (0, 6) 4 5 = -9 := by
  decide +kernel

-- With the sequences exchanged, (C3) fails for `(1, 5)` in the loop of `(0, 6)` (`3 / 16 < 1 / 4`).
unseal loopTable in
example : sparseLoopTable EB EA (1 / 4) (3 / 16) (1 / 4) σ₀ (-1) score₀ (0, 5) (0, 6) 4 5 = -9 := by
  decide +kernel

-- (C3) fails for `(1, 5)` in the loop of `(0, 6)` (`3 / 16 < 1 / 4`), though `(1, 4)` passes in
-- the loop of `(0, 5)`: only gaps.
unseal loopTable in
example : sparseLoopTable EA EB (1 / 4) (1 / 2) (1 / 4) σ₀ (-1) score₀ (0, 6) (0, 5) 5 4 = -9 := by
  decide +kernel

/-- Pair-match scores `1000 a₁.1 + 100 a₁.2 + 10 b₁.1 + b₁.2`, which read all four ends. -/
def score₁ (a₁ b₁ : ℕ × ℕ) : ℤ := 1000 * a₁.1 + 100 * a₁.2 + 10 * b₁.1 + b₁.2

-- The match of `(1, 5)` with `(1, 4)` passes both pairs to the score:
-- `score₁ (1, 5) (1, 4) = 1514`.
unseal loopTable in
example :
    sparseLoopTable EA EB (1 / 4) (3 / 8) (1 / 8) σ₀ (-1) score₁ (0, 6) (0, 5) 5 4 = 1514 := by
  decide +kernel

-- At `θ₁ = 2 / 5` the pair `(1, 5)` (probability `7 / 16`) is a candidate but `(0, 5)` (`6 / 16`)
-- is not: the match is made with the left end `1`.
unseal loopTable in
example : sparseLoopTable EA EB (2 / 5) (3 / 8) (1 / 8) σ₀ (-1) score₀ (0, 6) (0, 5) 5 4 = 15 := by
  decide +kernel

/-! ### Quadratic time and space -/

example : entryCount EA EB (1 / 4) (3 / 8) (1 / 8) = 97 := by decide +kernel
example : entryCount EA EB (1 / 4) (1 / 8) (1 / 8) = 162 := by decide +kernel
example : entryCount EA EB (3 / 8) (1 / 8) (1 / 4) = 114 := by decide +kernel
example : caseCount EA EB (1 / 4) (3 / 8) (1 / 8) = 256 := by decide +kernel
example : caseCount EA EB (1 / 4) (1 / 8) (1 / 8) = 417 := by decide +kernel
example : caseCount EA EB (3 / 8) (1 / 8) (1 / 4) = 296 := by decide +kernel

example : (caseCount EA EB (1 / 4) (3 / 8) (1 / 8) : ℚ) * ((1 / 4) ^ 2 * min (3 / 8) (1 / 8) ^ 2)
    ≤ 15 * ((sA.length : ℚ) * sB.length) :=
  caseCount_mul_le EA EB _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩
example : (entryCount EA EB (1 / 4) (3 / 8) (1 / 8) : ℚ) * ((1 / 4) ^ 2 * min (3 / 8) (1 / 8) ^ 2)
    ≤ 5 * ((sA.length : ℚ) * sB.length) :=
  entryCount_mul_le EA EB _ _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩

/-! ### Product weights and the Boltzmann ensemble -/

example (a : ℕ × ℕ) : (ofWeight gcP 2 sA (fun _ _ => 1) fun _ _ => zero_le_one).pairProb a =
    Cslib.Bioinformatics.RNA.PartitionFunction.pairProb gcP 2 sA (fun _ _ => 1) a.1 a.2 :=
  pairProb_ofWeight _ _ _ _ _ a

/-- A loop energy model (non-vacuity witness). -/
noncomputable def L₀ : LoopEnergy where
  hairpin _ _ := 4
  interior _ _ _ _ := -2
  multiA := 3
  multiB := 0
  multiC := 0

example : (boltzmann gcP 2 sA L₀ 1).prob (fun _ => True) = 1 := prob_true_boltzmann _ _ _ _ _

example : (ofWeight gcP 2 sA (fun i j => i + j) fun i j => by positivity).weight P₂ = 6 * 6 := by
  simp [ofWeight, Cslib.Bioinformatics.RNA.PartitionFunction.weight, P₂]
  norm_num
example : P₂ ∈ (ofWeight gcP 2 sA (fun _ _ => 1) fun _ _ => zero_le_one).support :=
  (mem_structures gcP 2 sA P₂).mpr (isStructure_of_mem P₂ (by decide))
example : P₁ ∈ (boltzmann gcP 2 sA L₀ 1).support :=
  (mem_structures gcP 2 sA P₁).mpr (isStructure_of_mem P₁ (by decide))
example : (boltzmann gcP 2 sA L₀ 1).weight P₁ = Real.exp (-4) := by
  have hb : branches ({(0, 6)} : Finset (ℕ × ℕ)) (0, 6) = ∅ := by decide
  simp [boltzmann, freeEnergy, loopEnergy, P₁, hb, L₀]
example : (boltzmann gcP 2 sA L₀ 2).weight P₁ = Real.exp (-2) := by
  have hb : branches ({(0, 6)} : Finset (ℕ × ℕ)) (0, 6) = ∅ := by decide
  simp [boltzmann, freeEnergy, loopEnergy, P₁, hb, L₀]
  norm_num

/-- An ensemble whose only structure has weight `0`: every probability is `0` (division by a zero
total weight). -/
def E₀ : Ensemble gcP 2 sA ℚ where
  support := {∅}
  weight _ := 0
  isStructure P hP := by
    rw [mem_singleton] at hP
    subst hP
    exact ⟨by simp, by simp, by simp, by simp⟩
  weight_nonneg _ _ := le_rfl

example : E₀.prob (fun _ => True) = 0 := by decide +kernel

/-! ### The lightweight score and optimization target -/

/-- A concrete lightweight score: pair spans, score `2` per matched position, and gap score `-1`. -/
def lightweightScore : ScoreModel ℤ where
  pairA a := (a.2 : ℤ) - a.1
  pairB b := (b.2 : ℤ) - b.1
  baseSimilarity _ _ := 2
  gap := -1

example : indelCount sA.length sB.length Al₁ = 3 := by decide +kernel

example : tripleScore lightweightScore sA.length sB.length P₂ T₂ Al₁ = 25 := by
  decide +kernel

example : tripleScore lightweightScore 0 0 ∅ ∅ ∅ = 0 := by decide +kernel

/-- The all-zero score, used to check the sparse optimization target. -/
def zeroScore : ScoreModel ℤ where
  pairA _ := 0
  pairB _ := 0
  baseSimilarity _ _ := 0
  gap := 0

/-- Recurrence data with impossible insertion states at every index. -/
def bottomTables : RecurrenceTables ℤ where
  d _ _ := 0
  insertA _ _ _ := ⊥
  insertB _ _ _ := ⊥

-- With `θ₂ < θ₃`, position `5` is represented through (C2), but the pair ending there fails (C3).
example : EA.IsRepresented (1 / 4) (1 / 8) (1 / 4) (0, 6) 5 := by decide +kernel
example : ¬ IsInternalPairCase EA (1 / 4) (1 / 4) (0, 6) (1, 5) 5 := by
  decide +kernel

example (a b : ℕ × ℕ) :
    bottomTables.insertA a b 0 = ⊥ ∧ bottomTables.insertB a b 0 = ⊥ := by
  simp [bottomTables]

example (tables : RecurrenceTables ℤ)
    (h : SatisfiesRecurrence EA EB (1 / 4) (1 / 8) (1 / 4) zeroScore tables) :
    tables.insertA (0, 6) (0, 5) 0 = ⊥ ∧ tables.insertB (0, 6) (0, 5) 0 = ⊥ :=
  h.1 (0, 6) (by decide +kernel) (0, 5) (by decide +kernel)

example (a b : ℕ × ℕ) :
    wholeLoopDeleteValue EA (1 / 4) (1 / 8) (1 / 4) zeroScore bottomTables a b 0 = ⊥ ∧
      wholeLoopInsertValue EB (1 / 4) (1 / 8) (1 / 4) zeroScore bottomTables a b 0 = ⊥ := by
  simp [wholeLoopDeleteValue, wholeLoopInsertValue, predecessor, bottomTables, zeroScore]

example :
    recurrenceLoopTable EA EB (1 / 4) (1 / 2) (1 / 4) zeroScore bottomTables
      (0, 6) (0, 5) 5 4 =
    sparseLoopTable EA EB (1 / 4) (1 / 2) (1 / 4) zeroScore.baseSimilarity zeroScore.gap
      (pairMatchScore zeroScore bottomTables) (0, 6) (0, 5) 5 4 := rfl

/-- A large score for matching the two external candidate pairs. -/
def externalPairScore (a b : ℕ × ℕ) : ℤ :=
  if a = (0, 6) ∧ b = (0, 5) then 100 else 0

example :
    externalLoopTable EA EB (1 / 4) lightweightScore.baseSimilarity lightweightScore.gap
      externalPairScore sA.length sB.length = 100 := by
  decide +kernel

/-- The concrete structure-alignment result. -/
def result₁ : Result where
  structureA := P₂
  structureB := T₂
  alignment := Al₁

/-- The empty result, optimal for the all-zero score whenever it is sparse. -/
def emptyResult : Result where
  structureA := ∅
  structureB := ∅
  alignment := ∅

example : IsBestSparse EA EB 0 0 0 zeroScore emptyResult := by
  constructor
  · constructor
    · exact ⟨⟨by simp [emptyResult], by simp [emptyResult], by simp [emptyResult],
          by simp [emptyResult]⟩,
        ⟨by simp [emptyResult], by simp [emptyResult], by simp [emptyResult],
          by simp [emptyResult]⟩,
        by simp [IsAlignment, emptyResult], by simp [emptyResult], by simp [emptyResult]⟩
    · simp [emptyResult]
    · simp [emptyResult]
    · simp [emptyResult]
    · simp [emptyResult]
    · simp [emptyResult]
  · intro S T Al _
    simp [tripleScore, zeroScore]

/-- The concrete result packaged with recurrence data. -/
def computation₁ : Computation ℤ where
  tables := bottomTables
  result := result₁

example : computation₁.tables.d (0, 6) (0, 5) = 0 := rfl
example : computation₁.result.alignment = Al₁ := rfl

end Cslib.Bioinformatics.RNA.SparseSankoff
