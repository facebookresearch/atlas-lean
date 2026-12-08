/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.ErrorRegionSignatures
import Mathlib.Tactic.IntervalCases

/-!
# Tests for error-region length signatures

Concrete reads over the alphabet `Fin 4`, with `A, C, G, T = 0, 1, 2, 3`, and `k = 4` unless a
test says otherwise. Each error fixture is a true sequence `t` and a read `r` obtained from it by
one error, with the solid words those that are `4`-mers of `t` (`solidOf t`):

* `tRep → rRep`: the `A` at position `6` of `GTCAGCAACGAA` becomes `C`; the error region is
  `[3, 6]`, of length `4`.
* `tIns1 → rIns1`: an `A` inserted at position `5` of `TTGTTGGCCC`, between `T` and `G`
  (`Ins_1`); the region is `[2, 5]`, of length `4`.
* `tIns3 → rIns3`: a third `C` inserted into the run `CC` of `AAGTGCCTGATG` (`Ins_3`); the region
  is `[4, 5]`, of length `2`, followed by `CC`.
* `tDel0 → rDel0`: the isolated `T` at position `6` of `ACTCGGTGTAAT` deleted (`Del_0`); the
  region is `[3, 5]`, of length `3`.
* `tDel2 → rDel2`: one `T` deleted from the run `TTT` of `TGGACATTTCTCGC` (`Del_2`); the region
  is `[5, 5]`, of length `1`, followed by `TT` after the letter `A`.
* `tAmb₁ = AAAACAAAA`, `tAmb₂ = AAAACACAAAA` and `rAmb = AAAACCAAAA`: the read arises from
  `tAmb₁` by an insertion `Ins_2` and from `tAmb₂` by a deletion `Del_0`, and both cause its
  region `[2, 4]`, of length `3`, with the solid words the `4`-mers of `tAmb₁`.

The other tests: the windows of `rRep`; the `k`-counts of `AC`, `CA` and `ACA` in the reads
`ACAC, ACAC, GAC` and the thresholds `4` and `5`; the tail regions `[0, 1]` of `TGTCCTCAT` and
`[4, 5]` of `GATCAGCTG`, and the interval `[1, 1]` of `TGTCCTCAT`, which is not maximal; the bound
`e + k ≤ |r|` on `ACG` with `k = 2`, for a solidity predicate that accepts the empty word; windows
preserved only by their offset from the end; and non-vacuity of `CausedBy` for KEC's solidity
`IsSolid` with the reads `t, t, t, r`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.ErrorRegionSignatures

open Domains.Biology.ComputationalBiology.ErrorRegionSignatures
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)
open Domains.Biology.ComputationalBiology.UniqueLmerAbundance (lmer)

/-- The letter `A`. -/
abbrev A : Fin 4 := 0
/-- The letter `C`. -/
abbrev C : Fin 4 := 1
/-- The letter `G`. -/
abbrev G : Fin 4 := 2
/-- The letter `T`. -/
abbrev T : Fin 4 := 3

instance {α : Type*} [DecidableEq α] (k : ℕ) (t r : List α) (q : ℕ) :
    Decidable (Preserved k t r q) := by
  unfold Preserved; infer_instance

instance {α : Type*} (solid : List α → Prop) [DecidablePred solid] (k : ℕ) (r : List α)
    (b e : ℕ) : Decidable (IsErrorRegion solid k r b e) := by
  unfold IsErrorRegion; infer_instance

instance {α : Type*} (k : ℕ) (r : List α) (b e : ℕ) : Decidable (IsTail k r b e) := by
  unfold IsTail; infer_instance

instance {α : Type*} [DecidableEq α] (k : ℕ) (reads : Multiset (List α)) (ter : ℕ)
    (s : List α) : Decidable (IsSolid k reads ter s) := by
  unfold IsSolid; infer_instance

/-- The solid words of a fixture: the `4`-mers of the true sequence `t`. -/
abbrev solidOf (t : List (Fin 4)) : List (Fin 4) → Prop := fun s => s ∈ kmers 4 t

/-! ### Fixtures -/

/-- `GTCAGCAACGAA`. -/
abbrev tRep : List (Fin 4) := [G, T, C, A, G, C, A, A, C, G, A, A]
/-- `GTCAGCCACGAA`: the `A` at position `6` of `tRep` replaced by `C`. -/
abbrev rRep : List (Fin 4) := [G, T, C, A, G, C, C, A, C, G, A, A]
/-- `TTGTTGGCCC`. -/
abbrev tIns1 : List (Fin 4) := [T, T, G, T, T, G, G, C, C, C]
/-- `TTGTTAGGCCC`: an `A` inserted at position `5` of `tIns1`. -/
abbrev rIns1 : List (Fin 4) := [T, T, G, T, T, A, G, G, C, C, C]
/-- `AAGTGCCTGATG`. -/
abbrev tIns3 : List (Fin 4) := [A, A, G, T, G, C, C, T, G, A, T, G]
/-- `AAGTGCCCTGATG`: a third `C` in the run `CC` of `tIns3`. -/
abbrev rIns3 : List (Fin 4) := [A, A, G, T, G, C, C, C, T, G, A, T, G]
/-- `ACTCGGTGTAAT`. -/
abbrev tDel0 : List (Fin 4) := [A, C, T, C, G, G, T, G, T, A, A, T]
/-- `ACTCGGGTAAT`: the isolated `T` at position `6` of `tDel0` deleted. -/
abbrev rDel0 : List (Fin 4) := [A, C, T, C, G, G, G, T, A, A, T]
/-- `TGGACATTTCTCGC`. -/
abbrev tDel2 : List (Fin 4) := [T, G, G, A, C, A, T, T, T, C, T, C, G, C]
/-- `TGGACATTCTCGC`: one `T` deleted from the run `TTT` of `tDel2`. -/
abbrev rDel2 : List (Fin 4) := [T, G, G, A, C, A, T, T, C, T, C, G, C]
/-- `AAAACAAAA`. -/
abbrev tAmb₁ : List (Fin 4) := [A, A, A, A, C, A, A, A, A]
/-- `AAAACACAAAA`. -/
abbrev tAmb₂ : List (Fin 4) := [A, A, A, A, C, A, C, A, A, A, A]
/-- `AAAACCAAAA`. -/
abbrev rAmb : List (Fin 4) := [A, A, A, A, C, C, A, A, A, A]

/-! ### Windows, `k`-counts and solidity -/

example : lmer 4 rRep 3 = [A, G, C, C] := by decide
example : lmer 4 rRep 10 = [A, A] := by decide
example : (kmers 4 rRep)[3]? = some (lmer 4 rRep 3) := by decide

/-- The reads `ACAC`, `ACAC` and `GAC`. -/
abbrev reads₀ : Multiset (List (Fin 4)) := ↑[[A, C, A, C], [A, C, A, C], [G, A, C]]

example : kCount 2 reads₀ [A, C] = 5 := by decide
example : kCount 2 reads₀ [C, A] = 2 := by decide
example : kCount 3 reads₀ [A, C, A] = 2 := by decide
example : IsSolid 2 reads₀ 4 [A, C] := by decide
example : ¬ IsSolid 2 reads₀ 5 [A, C] := by decide

/-! ### Regions -/

example : regionLength 3 6 = 4 := by decide
example : regionLength 5 5 = 1 := by decide
example : IsTail 4 rRep 0 2 := by decide
example : IsTail 4 rRep 5 8 := by decide
example : ¬ IsTail 4 rRep 3 6 := by decide

example : IsErrorRegion (solidOf tRep) 4 rRep 3 6 := by decide
example : IsErrorRegion (solidOf tIns1) 4 rIns1 2 5 := by decide
example : IsErrorRegion (solidOf tIns3) 4 rIns3 4 5 := by decide
example : IsErrorRegion (solidOf tDel0) 4 rDel0 3 5 := by decide
example : IsErrorRegion (solidOf tDel2) 4 rDel2 5 5 := by decide
example : IsErrorRegion (solidOf tAmb₁) 4 rAmb 2 4 := by decide
example : ¬ IsErrorRegion (solidOf tRep) 4 rRep 2 6 := by decide
example : ¬ IsErrorRegion (solidOf tRep) 4 rRep 3 7 := by decide
example : ¬ IsErrorRegion (solidOf tRep) 4 rRep 4 6 := by decide
example : ¬ IsErrorRegion (solidOf tRep) 4 rRep 3 5 := by decide
example : ¬ IsErrorRegion (solidOf tRep) 4 rRep 8 7 := by decide

/-- Tail regions: `[0, 1]` of `TGTCCTCAT` (from `TTTCCTCAT`) and `[4, 5]` of `GATCAGCTG` (from
`GATCAGCAG`). -/
example : IsErrorRegion (solidOf [T, T, T, C, C, T, C, A, T]) 4 [T, G, T, C, C, T, C, A, T] 0 1 ∧
    IsErrorRegion (solidOf [G, A, T, C, A, G, C, A, G]) 4 [G, A, T, C, A, G, C, T, G] 4 5 := by
  decide

/-- `[1, 1]` of `TGTCCTCAT` is not an error region: the window at `0` before it is weak too. -/
example :
    ¬ IsErrorRegion (solidOf [T, T, T, C, C, T, C, A, T]) 4 [T, G, T, C, C, T, C, A, T] 1 1 := by
  decide

/-- The solid words `[]` and `AC`. -/
abbrev solid₀ : List (Fin 4) → Prop := fun s => s = [] ∨ s = [A, C]

/-- For `k = 2` the windows of `ACG` at `0, 1, 2, 3` are `AC`, `CG`, `G` and `[]`: `[1, 1]` is an
error region, and `[1, 2]`, which passes the last start `1`, is not. -/
example : IsErrorRegion solid₀ 2 [A, C, G] 1 1 ∧ ¬ IsErrorRegion solid₀ 2 [A, C, G] 1 2 := by
  decide

/-! ### Preserved windows -/

example : ∀ q < 12, ¬ Preserved 4 tRep rRep q ↔ 3 ≤ q ∧ q ≤ 6 := by decide
example : ∀ q < 11, ¬ Preserved 4 tIns1 rIns1 q ↔ 2 ≤ q ∧ q ≤ 5 := by decide
example : ∀ q < 13, ¬ Preserved 4 tIns3 rIns3 q ↔ 4 ≤ q ∧ q ≤ 5 := by decide
example : ∀ q < 11, ¬ Preserved 4 tDel0 rDel0 q ↔ 3 ≤ q ∧ q ≤ 5 := by decide
example : ∀ q < 13, ¬ Preserved 4 tDel2 rDel2 q ↔ 5 ≤ q ∧ q ≤ 5 := by decide

/-- After the insertion of `A` at the front of `CGTA`, the window `CG` of `ACGTA` at `1` is
preserved by its offset from the end only. -/
example : Preserved 2 [C, G, T, A] [A, C, G, T, A] 1 := by decide

/-- The window `A` of `CCACCC` at `2` is not preserved from `A`: the offset from the end exists
only when `|r| ≤ q + |t|`. -/
example : ¬ Preserved 1 [A] [C, C, A, C, C, C] 2 := by decide

/-! ### Regions caused by the error -/

example : CausedBy (solidOf tRep) 4 tRep rRep := by
  intro q hq
  have : q ≤ 8 := by simp at hq; omega
  interval_cases q <;> decide

example : CausedBy (solidOf tIns1) 4 tIns1 rIns1 := by
  intro q hq
  have : q ≤ 7 := by simp at hq; omega
  interval_cases q <;> decide

example : CausedBy (solidOf tIns3) 4 tIns3 rIns3 := by
  intro q hq
  have : q ≤ 9 := by simp at hq; omega
  interval_cases q <;> decide

example : CausedBy (solidOf tDel0) 4 tDel0 rDel0 := by
  intro q hq
  have : q ≤ 7 := by simp at hq; omega
  interval_cases q <;> decide

example : CausedBy (solidOf tDel2) 4 tDel2 rDel2 := by
  intro q hq
  have : q ≤ 9 := by simp at hq; omega
  interval_cases q <;> decide

/-- Every window solid: the window `AGCC` of `rRep` at `3` is not preserved. -/
example : ¬ CausedBy (fun _ => True) 4 tRep rRep := fun h =>
  absurd ((h 3 (by decide)).1 trivial) (by decide)

/-- No window solid: the window `GTCA` of `rRep` at `0` is preserved. -/
example : ¬ CausedBy (fun _ => False) 4 tRep rRep := fun h =>
  (h 0 (by decide)).2 (by decide)

/-- The last window `CGAA` of `rRep`, at `8`, is preserved but not solid here. -/
example : ¬ CausedBy (fun s => s ∈ kmers 4 tRep ∧ s ≠ [C, G, A, A]) 4 tRep rRep := fun h =>
  absurd ((h 8 (by decide)).2 (by decide)).2 (by decide)

/-- **Non-vacuity with KEC's solidity.** With the reads `tRep, tRep, tRep, rRep` and the
threshold `1`, the solid `4`-mers of `rRep` are exactly its preserved windows. -/
example : CausedBy (IsSolid 4 ↑[tRep, tRep, tRep, rRep] 1) 4 tRep rRep := by
  intro q hq
  have : q ≤ 8 := by simp at hq; omega
  interval_cases q <;> decide

/-! ### Single-nucleotide errors -/

example : SingleError .rep tRep rRep := ⟨[G, T, C, A, G, C], [A, C, G, A, A], A, C, by decide,
  rfl, rfl⟩
example : SingleError (.ins 1) tIns1 rIns1 := ⟨by decide, [T, T, G, T, T], [G, G, C, C, C], A,
  by decide, by decide, rfl, rfl⟩
example : SingleError (.ins 3) tIns3 rIns3 := ⟨by decide, [A, A, G, T, G], [T, G, A, T, G], C,
  by decide, by decide, rfl, rfl⟩
example : SingleError (.del 0) tDel0 rDel0 := ⟨[A, C, T, C, G, G], [G, T, A, A, T], T,
  by decide, by decide, rfl, rfl⟩
example : SingleError (.del 2) tDel2 rDel2 := ⟨[T, G, G, A, C, A], [C, T, C, G, C], T,
  by decide, by decide, rfl, rfl⟩
example : SingleError (.ins 2) tAmb₁ rAmb := ⟨by decide, [A, A, A, A], [A, A, A, A], C,
  by decide, by decide, rfl, rfl⟩
example : SingleError (.del 0) tAmb₂ rAmb := ⟨[A, A, A, A, C], [C, A, A, A, A], A,
  by decide, by decide, rfl, rfl⟩

/-- A substitution changes a letter. -/
example : ¬ SingleError .rep [A, C] [A, C] := by
  rintro ⟨u, v, c, c', hc, h₁, h₂⟩
  have h : u ++ c :: v = u ++ c' :: v := h₁.symm.trans h₂
  simp only [List.append_cancel_left_eq, List.cons.injEq] at h
  exact hc h.1

/-- There is no insertion `Ins_0`. -/
example : ¬ SingleError (.ins 0) [A, C] [A, C] := by
  rintro ⟨hp, -⟩
  omega

/-- A third `G` in the run `GG` of `AGGC` is an insertion `Ins_3`, not `Ins_1`. -/
example : ¬ SingleError (.ins 1) [A, G, G, C] [A, G, G, G, C] := by
  rintro ⟨-, u, v, w, hu, hv, ht, hr⟩
  have hp : u ∈ [A, G, G, C].inits := (List.mem_inits _ _).2 ⟨v, by simpa using ht.symm⟩
  obtain rfl : v = [A, G, G, C].drop u.length := by rw [ht]; simp
  rw [show [A, G, G, C].inits = [[], [A], [A, G], [A, G, G], [A, G, G, C]] from rfl] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> revert w <;> decide

/-- Deleting one `G` from the run `GG` of `AGGC` is a deletion `Del_1`, not `Del_0`. -/
example : ¬ SingleError (.del 0) [A, G, G, C] [A, G, C] := by
  rintro ⟨u, v, c, hu, hv, ht, hr⟩
  have hp : u ∈ [A, G, G, C].inits := (List.mem_inits _ _).2 ⟨_, by simpa using ht.symm⟩
  obtain rfl : v = [A, G, G, C].drop (u.length + 1) := by rw [ht]; simp
  rw [show [A, G, G, C].inits = [[], [A], [A, G], [A, G, G], [A, G, G, C]] from rfl] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> revert c <;> decide

/-! ### The theorems on the fixtures -/

example : regionLength 3 6 = 4 :=
  regionLength_of_rep (solid := solidOf tRep) (t := tRep) (r := rRep)
    ⟨[G, T, C, A, G, C], [A, C, G, A, A], A, C, by decide, rfl, rfl⟩
    (fun q hq => by have : q ≤ 8 := (by simp at hq; omega); interval_cases q <;> decide)
    (by decide) (by decide)

/-- After the insertion `Ins_3`, `tIns3` is `rIns3` with the letter at position `5` removed. -/
example : tIns3 = rIns3.eraseIdx 5 := by decide

/-- After the deletion `Del_2`, `tDel2` is `rDel2` with a second `T` inserted at position `6`. -/
example : tDel2 = rDel2.insertIdx 6 T := by decide

/-- **The ambiguous case `Ins_2`/`Del_0`.** The region `[2, 4]` of `rAmb` is caused both by an
insertion `Ins_2` into `tAmb₁` and by a deletion `Del_0` from `tAmb₂`. -/
example : CausedBy (solidOf tAmb₁) 4 tAmb₁ rAmb ∧ CausedBy (solidOf tAmb₁) 4 tAmb₂ rAmb := by
  constructor <;>
  · intro q hq
    have : q ≤ 6 := by simp at hq; omega
    interval_cases q <;> decide

end DomainsTest.Biology.ComputationalBiology.ErrorRegionSignatures
