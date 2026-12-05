/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Filtering.BlockChain
public meta import CSLibExt.Bioinformatics.Filtering.BlockChain
import all CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm

/-!
# Block-chain lemma tests

* The source's example of Section 2.2, `AATT` and `ATAT` with `d = 2` and four blocks of width
  `1`: their 13 matches, the canonical one among them, and the canonicity check on matches, with
  its cost; and the cost of blocks of width `0`.
* A pair with a deletion and an insertion, whose pattern sits at offset `-1`, and blocks of
  width `2`.
* The affine-gap bound at `γo = γe = 1`, `d = 4`, and the floor below `0` when `d < 2 γo`.
* Why the affine block-chain lemma assumes `γe ≥ 1`: with `γo = 1` and `γe = 1 / 10`, two
  strings of length `12` have an alignment of affine cost `3` but share no pattern of `12 - 3`
  blocks of width `1`.
-/

public section

namespace CSLibExtTest.Bioinformatics.Filtering.BlockChain

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Filtering.BlockChain

/-! ### The source's example -/

def aatt : List Char := ['A', 'A', 'T', 'T']
def atat : List Char := ['A', 'T', 'A', 'T']
def unitWidths (b : ℕ) : Fin b → ℕ := fun _ => 1

example : (editDistance aatt atat).ret.distance = 2 := by decide

-- The matches `(y, p)`: blocks `y 0 < y 1` of `AATT` and offsets in `{-1, 0, 1}`.
def matches₂ : List ((Fin 4 × Fin 4) × ℤ × ℤ) :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).flatMap fun b =>
    (offsets 2).flatMap fun r => (offsets 2).filterMap fun r' =>
      if a < b ∧ occursAtB (unitWidths 4) aatt atat a r = true ∧
          occursAtB (unitWidths 4) aatt atat b r' = true then
        some ((a, b), r, r')
      else none

#guard matches₂.length = 13

-- Exactly one of them passes the canonicity check: blocks `0, 1` with offsets `0, -1`.
#guard (matches₂.filter fun m =>
    (canonicalCheck (unitWidths 4) 2 aatt atat ![m.1.1, m.1.2] ![m.2.1, m.2.2]).ret).map
      (fun m => (m.1.1.val, m.1.2.val, m.2.1, m.2.2)) = [(0, 1, 0, -1)]

theorem isMatch_aatt : IsMatch (unitWidths 4) 2 aatt atat ![0, 1] ![0, -1] := by
  refine ⟨Fin.strictMono_iff_lt_succ.mpr (by decide), by decide, fun m => ?_⟩
  rw [← occursAtB_iff]
  revert m
  decide

example : IsCanonicalMatch (unitWidths 4) 2 aatt atat ![0, 1] ![0, -1] :=
  ((canonicalCheck_spec (ℓ := 4) (unitWidths 4) (by decide) aatt atat _ _).1 isMatch_aatt).mp
    (by decide)

-- The same blocks with offsets `0, 1` form a match that is not canonical.
example : ¬ IsCanonicalMatch (unitWidths 4) 2 aatt atat ![0, 1] ![0, 1] := by
  have hm : IsMatch (unitWidths 4) 2 aatt atat ![0, 1] ![0, 1] := by
    refine ⟨Fin.strictMono_iff_lt_succ.mpr (by decide), by decide, fun m => ?_⟩
    rw [← occursAtB_iff]
    revert m
    decide
  rw [← ((canonicalCheck_spec (ℓ := 4) (unitWidths 4) (by decide) aatt atat _ _).1 hm)]
  decide

-- On blocks `2, 3` with offsets `1, 0` the check scans the `4` blocks, tries them at `12`
-- offsets and compares `9` letters, `25` operations within the bound `b + (d + 1)(b + ℓ) = 28`,
-- and finds the match not canonical. On the canonical match it charges `10` operations.
example : (canonicalCheck (unitWidths 4) 2 aatt atat ![2, 3] ![1, 0]).ret = false ∧
    (canonicalCheck (unitWidths 4) 2 aatt atat ![2, 3] ![1, 0]).time = 25 := by decide
example : (canonicalCheck (unitWidths 4) 2 aatt atat ![0, 1] ![0, -1]).time = 10 := by decide

-- Blocks of width `0` are charged too: with widths `0, 0, 2` and `d = 2`, the match `({1}, 0)`
-- of `[1, 1]` with itself is not canonical (block `0`, of width `0`, occurs at offset `0`), and
-- the check charges `9` operations before it stops at block `2`.
example : (canonicalCheck ![0, 0, 2] 2 [1, 1] [1, 1] ![1] ![0]).ret = false ∧
    (canonicalCheck ![0, 0, 2] 2 [1, 1] [1, 1] ![1] ![0]).time = 9 := by decide

-- The banded verification of the pair.
example : (bandedEditDistance aatt atat 2).ret = 2 ∧
    (bandedEditDistance aatt atat 2).time = 25 := by decide

/-! ### A deletion and an insertion; wider blocks -/

def del₁ : List ℕ := [1, 2, 3, 4, 5, 6]
def ins₇ : List ℕ := [2, 3, 4, 5, 6, 7]

example : (editDistance del₁ ins₇).ret.distance = 2 := by decide

-- Blocks `1, 2, 3, 4` of `del₁` occur in `ins₇` one position to the left.
example : ∀ k : Fin 4, occursAtB (unitWidths 6) del₁ ins₇ (k.succ.castSucc) (-1) = true := by
  decide

-- The block-chain lemma gives a pattern of `6 - 2` blocks, at offsets of absolute value `≤ 1`.
example : ∃ X : Pattern ℕ (unitWidths 6) (6 - 2), X.Matches del₁ 0 ∧ ∃ p : Fin (6 - 2) → ℤ,
    (∀ m, -((2 / 2 : ℕ) : ℤ) ≤ p m ∧ p m ≤ ((2 / 2 : ℕ) : ℤ)) ∧ X.Matches ins₇ p :=
  (block_chain_lemma (unitWidths 6) (by decide)).1 (by decide) del₁ ins₇ rfl rfl (by decide)

-- Three blocks of width `2` and a substitution in the middle block: blocks `0` and `2` at offset
-- `0` form the canonical match.
def pairs₁ : List ℕ := [1, 1, 2, 2, 3, 3]
def pairs₂ : List ℕ := [1, 1, 2, 9, 3, 3]

example : (editDistance pairs₁ pairs₂).ret.distance = 1 := by decide
example : (canonicalCheck ![2, 2, 2] 1 pairs₁ pairs₂ ![0, 2] ![0, 0]).ret = true := by decide
example : (canonicalCheck ![2, 2, 2] 1 pairs₁ pairs₂ ![0, 2] ![0, 0]).time = 8 := by decide

/-! ### Affine gap costs -/

-- Deleting the first letter and inserting a last one: one gap in each row.
def shiftAlignment : Alignment ℕ :=
  (some 1, none) :: ((List.range' 2 7).map fun a => (some a, some a)) ++ [(none, some 9)]

def shift₁ : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]
def shift₂ : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9]

theorem isAlignment_shift : IsAlignment shiftAlignment shift₁ shift₂ := by
  unfold IsAlignment
  decide

example : mismatches shiftAlignment = 0 ∧ gapOpenings shiftAlignment = 2 ∧
    gapColumns shiftAlignment = 2 ∧ gapsFirst shiftAlignment = 1 := by decide

example : affineCost 1 1 shiftAlignment = 4 := by
  have h : mismatches shiftAlignment = 0 ∧ gapOpenings shiftAlignment = 2 ∧
      gapColumns shiftAlignment = 2 := by decide
  simp only [affineCost, h.1, h.2.1, h.2.2]
  norm_num

-- The same cost, as minus the Gotoh score with gap-open score `-2` and gap-extend score `-1`.
example : affineScore (fun a b => if a == b then 0 else -1) (-2) (-1) shiftAlignment = -4 := by
  decide

-- At `γo = γe = 1` and `d = 4` the offsets are restricted to `|p| ≤ ⌊(4 - 2) / 2⌋ = 1`.
example : max 0 ⌊((4 : ℕ) - 2 * (1 : ℝ)) / (2 * 1)⌋ = 1 := by norm_num

example : ∃ X : Pattern ℕ (unitWidths 8) (8 - 4), X.Matches shift₁ 0 ∧ ∃ p : Fin (8 - 4) → ℤ,
    (∀ m, |p m| ≤ max 0 ⌊((4 : ℕ) - 2 * (1 : ℝ)) / (2 * 1)⌋) ∧ X.Matches shift₂ p ∧
    (gapsFirst shiftAlignment = 0 → ∀ m, p m = 0) := by
  refine ((block_chain_lemma (unitWidths 8) (by decide)).2.2.2.2.2.2.2.2 shift₁ shift₂
    shiftAlignment 1 1 rfl rfl isAlignment_shift).2.2.2.2 zero_le_one le_rfl ?_ (by decide)
  have h : mismatches shiftAlignment = 0 ∧ gapOpenings shiftAlignment = 2 ∧
      gapColumns shiftAlignment = 2 := by decide
  simp only [affineCost, h.1, h.2.1, h.2.2]
  norm_num

-- With `d = 1 < 2 γo` the floor is negative, and the bound is `0`.
example : ⌊((1 : ℕ) - 2 * (1 : ℝ)) / (2 * 1)⌋ = -1 ∧
    max 0 ⌊((1 : ℕ) - 2 * (1 : ℝ)) / (2 * 1)⌋ = 0 := by
  constructor <;> norm_num [Int.floor_eq_iff]

/-! ### Gap positions cheaper than substitutions -/

-- Five deletions, seven matches and five insertions.
def cheapGaps₁ : List ℕ := List.replicate 5 0 ++ List.replicate 7 1
def cheapGaps₂ : List ℕ := List.replicate 7 1 ++ List.replicate 5 2

def cheapAlignment : Alignment ℕ :=
  List.replicate 5 (some 0, none) ++ List.replicate 7 (some 1, some 1) ++
    List.replicate 5 (none, some 2)

theorem isAlignment_cheap : IsAlignment cheapAlignment cheapGaps₁ cheapGaps₂ := by
  unfold IsAlignment
  decide

-- Its affine cost with `γo = 1` and `γe = 1 / 10` is `0 + 2 · 1 + 10 · (1 / 10) = 3`.
example : affineCost 1 (1 / 10) cheapAlignment = 3 := by
  have h : mismatches cheapAlignment = 0 ∧ gapOpenings cheapAlignment = 2 ∧
      gapColumns cheapAlignment = 10 := by decide
  simp only [affineCost, h.1, h.2.1, h.2.2]
  norm_num

-- No pattern of `12 - 3 = 9` blocks of width `1` matches `cheapGaps₁` with all offsets `0` and
-- `cheapGaps₂` with any offsets: its block `1` lies among the first five, a `0`, which
-- `cheapGaps₂` lacks.
example (X : Pattern ℕ (unitWidths 12) 9) (p : Fin 9 → ℤ) (hs : X.Matches cheapGaps₁ 0) :
    ¬ X.Matches cheapGaps₂ p := by
  intro ht
  have hy := X.strictMono_block
  have hstep : ∀ i : Fin 8, (X.block i.castSucc : ℕ) < X.block i.succ := fun _ =>
    hy Fin.castSucc_lt_succ
  have h1 := hstep 1
  have h2 := hstep 2
  have h3 := hstep 3
  have h4 := hstep 4
  have h5 := hstep 5
  have h6 := hstep 6
  have h7 := hstep 7
  have h8 := (X.block 8).isLt
  simp only [Fin.castSucc_one, Fin.succ_one_eq_two] at h1
  have hle : (X.block 1 : ℕ) ≤ 4 := by
    change (X.block 1 : ℕ) < X.block 2 at h1
    change (X.block 2 : ℕ) < X.block 3 at h2
    change (X.block 3 : ℕ) < X.block 4 at h3
    change (X.block 4 : ℕ) < X.block 5 at h4
    change (X.block 5 : ℕ) < X.block 6 at h5
    change (X.block 6 : ℕ) < X.block 7 at h6
    change (X.block 7 : ℕ) < X.block 8 at h7
    omega
  have hq : ∀ k : Fin 12, blockStart (unitWidths 12) k = k := by decide
  obtain ⟨n, hn, hw⟩ := hs 1
  obtain ⟨n', -, hw'⟩ := ht 1
  rw [hq, Pi.zero_apply, add_zero] at hn
  have hn' : n = X.block 1 := by omega
  have key : ∀ k : Fin 12, (k : ℕ) ≤ 4 → (cheapGaps₁.drop k).take 1 = [0] := by decide
  have hword : X.word 1 = [0] := by
    rw [← hw, hn']
    exact key _ hle
  rw [hword, show unitWidths 12 (X.block 1) = 1 from rfl] at hw'
  have hmem : 0 ∈ cheapGaps₂ := by
    have : (0 : ℕ) ∈ (cheapGaps₂.drop n').take 1 := by rw [hw']; simp
    exact List.mem_of_mem_drop (List.mem_of_mem_take this)
  revert hmem
  decide

end CSLibExtTest.Bioinformatics.Filtering.BlockChain
