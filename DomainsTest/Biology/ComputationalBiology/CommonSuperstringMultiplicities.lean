/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities
import Mathlib.Tactic.IntervalCases

/-!
# Tests for common superstring with multiplicities

Concrete checks of the solutions, the encoded instances, the decision problem, the blocks and the
encoding, and the map from binary Shortest Common Superstring of
`Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities`, and of Lemmas 4 and 5 on
concrete strings. Solutions, blocks, encodings, multiplicities, well-formedness and the map on
instances are evaluated by `decide` or `rfl`, infeasibility is proved from the clauses of
`IsSolution`, and the decision problem and the map on bitstrings are evaluated by unfolding them,
or, on images of the map, through `csmDec_fromSCS_iff`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.CommonSuperstringMultiplicities

open Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

private theorem decide_true {p : Prop} (inst : Decidable p) (h : p) : @decide p inst = true :=
  @decide_eq_true p inst h

private theorem decide_false {p : Prop} (inst : Decidable p) (h : ¬ p) :
    @decide p inst = false :=
  @decide_eq_false p inst h

/-! ### Blocks and the encoding -/

example : block 0 = [0, 0, 0, 1, 1, 1] := rfl

example : block 1 = [0, 0, 1, 0, 1, 1] := rfl

example : block 5 = [0, 0, 1, 0, 1, 1] := rfl

example : encode [] = [] := rfl

example : encode [1, 0] = [0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1] := rfl

example : encode [2] = [0, 0, 1, 0, 1, 1] := rfl

example : (encode [1, 0, 0]).count 0 = 9 ∧ (encode [1, 0, 0]).count 1 = 9 := by decide

/-! ### Solutions -/

/-- The strings `110` and `01`. -/
def R₁ : List (List ℕ) := [[1, 1, 0], [0, 1]]

/-- Two zeros and three ones (and three of every other symbol). -/
def l₁ (c : ℕ) : ℕ := if c = 0 then 2 else 3

/-- The string `01101`: `110` occurs in the middle, `01` at both ends. -/
def S₁ : List ℕ := [0, 1, 1, 0, 1]

example : IsSolution 2 R₁ l₁ S₁ := by decide

example : ¬ IsSolution 2 R₁ (fun _ => 3) S₁ := by decide

example : ¬ IsSolution 2 R₁ (fun _ => 2) S₁ := by decide

-- `00` is a subsequence of `01101` but not a substring
example : ¬ IsSolution 2 [[0, 1], [0, 0]] l₁ S₁ := by decide

-- the symbol `2` is outside the alphabet `{0, 1}`
example : ¬ IsSolution 2 [[0]] (fun c => if c = 0 then 1 else 0) [0, 2] := by decide

-- over `{0, 1, 2}` the count of `2` is checked too
example : ¬ IsSolution 3 R₁ l₁ S₁ := by decide

example : IsSolution 3 R₁ (fun c => if c = 0 then 2 else if c = 1 then 3 else 0) S₁ := by decide

/-! ### Encoded instances -/

/-- The strings `110` and `01` with multiplicities `l₀ = 2` and `l₁ = 3` in unary. -/
def inst₁ : Instance := (R₁, [[true, true], [true, true, true]])

example : inst₁.mult 0 = 2 := rfl

example : inst₁.mult 1 = 3 := rfl

example : inst₁.mult 4 = 0 := rfl

-- the multiplicity is the length of the entry, whatever its entries
example : Instance.mult ([], [[false, true]]) 0 = 2 := rfl

theorem wellFormed_inst₁ : inst₁.WellFormed 2 := by
  unfold Instance.WellFormed
  decide

example : ¬ inst₁.WellFormed 3 := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0, 2]], [[true], [true]]) := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0]], [[true]]) := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0]], [[true], [], []]) := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0]], [[false], []]) := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0]], [[true], [true, false]]) := by
  unfold Instance.WellFormed
  decide

example : ¬ Instance.WellFormed 2 ([[0], [2]], [[true], [true]]) := by
  unfold Instance.WellFormed
  decide

theorem feasible_inst₁ : inst₁.Feasible 2 := ⟨S₁, by decide⟩

-- the only solutions are `0000111` and `1110000`, of length `7`
example : Instance.Feasible 2 ([[0, 0, 0, 0], [1, 1, 1]],
    [List.replicate 4 true, List.replicate 3 true]) := ⟨[0, 0, 0, 0, 1, 1, 1], by decide⟩

-- `00` needs two zeros, but `l₀ = 1`
theorem not_feasible_zeroZero : ¬ Instance.Feasible 2 ([[0, 0]], [[true], [true]]) := by
  rintro ⟨S, -, hR, hc⟩
  have h1 := (hR [0, 0] (by simp)).sublist.count_le 0
  have h2 := hc 0 (by omega)
  simp [Instance.mult] at h1 h2
  omega

-- no strings and `l₀ = l₁ = 0`: the empty string is a solution
example : Instance.Feasible 2 ([], [[], []]) := ⟨[], by decide⟩

-- the second string `00` needs two zeros, but `l₀ = 1`
example : ¬ Instance.Feasible 2 ([[0], [0, 0]], [[true], [true]]) := by
  rintro ⟨S, -, hR, hc⟩
  have h1 := (hR [0, 0] (by simp)).sublist.count_le 0
  have h2 := hc 0 (by omega)
  simp [Instance.mult] at h1 h2
  omega

-- `2` lies outside `{0, 1}`, whatever the multiplicities
example : ¬ Instance.Feasible 2 ([[2]], [[true], [], [true]]) := by
  rintro ⟨S, hS, hR, -⟩
  have := hS 2 ((hR [2] (by simp)).subset (by simp))
  omega

/-! ### The decision problem -/

example : csmDec 2 (bitEncode inst₁) = true := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  exact decide_true _ ⟨wellFormed_inst₁, feasible_inst₁⟩

example : csmDec 2 (bitEncode (([[0, 0]], [[true], [true]]) : Instance)) = false := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  exact decide_false _ fun h => not_feasible_zeroZero h.2

/-- The string `2` with multiplicities `l₀ = l₁ = 0` and `l₂ = 1`, over `{0, 1, 2}`. -/
def inst₃ : Instance := ([[2]], [[], [], [true]])

example : csmDec 3 (bitEncode inst₃) = true := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  refine decide_true _ ⟨by unfold Instance.WellFormed inst₃; decide, [2], by decide⟩

example : csmDec 3 (bitEncode inst₁) = false := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  refine decide_false _ fun h => ?_
  have := h.1.2.1
  simp [inst₁] at this

-- feasible over `{0, 1}` (with `S = 0`), but with three multiplicities
example : csmDec 2 (bitEncode (([[0]], [[true], [], [true]]) : Instance)) = false := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  refine decide_false _ fun h => ?_
  have := h.1.2.1
  simp at this

-- feasible over `{0, 1}` (with `S = 0`), but `l₀` is not written in unary
example : csmDec 2 (bitEncode (([[0]], [[false], []]) : Instance)) = false := by
  unfold csmDec
  rw [bitDecode_bitEncode]
  refine decide_false _ fun h => ?_
  have := h.1.2.2 [false] (by simp) false (by simp)
  simp at this

example : csmDec 2 [true] = false := by
  unfold csmDec
  rw [show bitDecode (α := Instance) [true] = none by decide]

/-! ### The map from binary Shortest Common Superstring -/

-- `N = 4`, so `l₀ = l₁ = 3 min(3, 4) = 9`
example : fromSCS (2, [[0, 1], [1, 1]], 3) =
    ([encode [0, 1], encode [1, 1]], [List.replicate 9 true, List.replicate 9 true]) := by
  decide

-- `N = 4`, so `l₀ = l₁ = 3 min(10, 4) = 12`
example : fromSCS (2, [[0, 1], [1, 1]], 10) =
    ([encode [0, 1], encode [1, 1]], [List.replicate 12 true, List.replicate 12 true]) := by
  decide

-- `N = 2`, so `l₀ = l₁ = 3 min(1, 2) = 3`
example : fromSCS (2, [[0, 1]], 1) =
    ([encode [0, 1]], [List.replicate 3 true, List.replicate 3 true]) := by
  decide

example : fromSCS (3, [[0, 1]], 3) = ([], []) := by decide

example : fromSCS (1, [[0]], 3) = ([], []) := by decide

example : fromSCS (2, [[0, 2]], 3) = ([], []) := by decide

example : fromSCS (2, [[0, 1]], 0) = ([], []) := by decide

example : fromSCSBits (bitEncode ((2, [[0, 1], [1, 1]], 3) : ℕ × List (List ℕ) × ℕ)) =
    bitEncode (fromSCS (2, [[0, 1], [1, 1]], 3)) := by
  unfold fromSCSBits
  rw [bitDecode_bitEncode]

example : fromSCSBits (bitEncode ((3, [[0, 1]], 3) : ℕ × List (List ℕ) × ℕ)) =
    bitEncode (([], []) : Instance) := by
  unfold fromSCSBits
  rw [bitDecode_bitEncode]
  decide

example : fromSCSBits [true] = bitEncode (([], []) : Instance) := by
  unfold fromSCSBits
  rw [show bitDecode (α := ℕ × List (List ℕ) × ℕ) [true] = none by decide]

-- `010` has length `3` and contains `01` and `10`
example : csmDec 2 (bitEncode (fromSCS (2, [[0, 1], [1, 0]], 3))) = true :=
  (csmDec_fromSCS_iff _).mpr
    ⟨⟨⟨by decide, by decide⟩, rfl⟩, [0, 1, 0], by decide, by decide, by decide⟩

-- no string of length at most `2` contains both `01` and `10`
example : csmDec 2 (bitEncode (fromSCS (2, [[0, 1], [1, 0]], 2))) = false := by
  rw [Bool.eq_false_iff, ne_eq, csmDec_fromSCS_iff]
  rintro ⟨-, w, hw, hlen, hx⟩
  have h01 := hx [0, 1] (by simp)
  have h10 := hx [1, 0] (by simp)
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩
  · exact absurd h01.length_le (by simp)
  · exact absurd h01.length_le (by simp)
  · have ha := hw a (by simp)
    have hb := hw b (by simp)
    interval_cases a <;> interval_cases b <;> revert h01 h10 <;> decide
  · simp at hlen

/-! ### The lemmas on concrete strings -/

-- Lemma 4: the suffix `001011` of `T(01)` is the prefix of `T(10)`, and `1` is a suffix of `01`
example : 6 ∣ 6 ∧ [0, 1].drop ([0, 1].length - 6 / 6) = [1, 0].take (6 / 6) :=
  drop_encode_eq_take_encode (by decide) (by decide) (by decide) (by decide) (by decide)

-- Lemma 5: `T(1)` occurs in `T(01)` at position `6`, and `1` in `01` at position `1`
example : 6 ∣ 6 ∧ Cslib.Algorithms.Lean.StringMatching.MatchAt [1] [0, 1] (6 / 6) :=
  matchAt_encode_encode (by decide) (by decide) (by decide) (by decide)

end DomainsTest.Biology.ComputationalBiology.CommonSuperstringMultiplicities
