/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
public meta import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify

/-! Tests for the SUBSET-SUM verifier: the parser, `ssCheck` against brute force, and fuelled
runs of the machine against `ssCheck`. -/

namespace Cslib.Complexity.Karp.SSVerify.Tests

open Turing Computability MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier

/-- Step a `TM2` program, with fuel, until the next step would halt; return the last
configuration with a label. -/
private def runF {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) : ℕ → TM2.Cfg Γ Λ σ → TM2.Cfg Γ Λ σ
  | 0, c => c
  | n + 1, c => match TM2.step M c with
    | some c' => if c'.l.isSome then runF M n c' else c
    | none => c

/-- The final label of `prog` on `x` and `w`, with the fuel of `run`'s time bound. -/
private def verdict (x w : List Bool) : Option Lab :=
  (runF prog (16 * (x.length + w.length + 1) ^ 3) ⟨some start, false,
    fun k => if k = .X then x.map Sym.bit else if k = .W then w.map Sym.bit else []⟩).l

/-- The machine's verdict is `ssCheck`'s. -/
private def agrees (x w : List Bool) : Bool :=
  verdict x w == some (if ssCheck x w then .yes else .no)

/-- Every mask of length `n`. -/
private def masks : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (masks n).flatMap fun m => [false :: m, true :: m]

/-- The machine agrees with `ssCheck` on every mask as long as the instance. -/
private def agreesAll (as : List ℕ) (t : ℕ) : Bool :=
  (masks as.length).all fun w => agrees (encodeSS as t) w

/-- Brute force: does some sublist of `as` sum to `t`? -/
private def hits (as : List ℕ) (t : ℕ) : Bool := as.sublists.any fun l => l.sum == t

/-- `ssCheck` with some mask of length `|as|` is the brute-force answer. -/
private def checkMatches (as : List ℕ) (t : ℕ) : Bool :=
  (masks as.length).any (ssCheck (encodeSS as t)) == hits as t

-- The parser inverts the encoding, including zeros (`encodeNat 0 = []`) and no numbers.
#guard decodeSS (encodeSS [3, 5, 6] 11) = some ([3, 5, 6], 11)
#guard decodeSS (encodeSS [0, 2, 0] 0) = some ([0, 2, 0], 0)
#guard decodeSS (encodeSS [] 7) = some ([], 7)
#guard decodeSS (encodeSS [255, 1] 256) = some ([255, 1], 256)

-- Four powers of two with target 15: the target frame and the four item frames occupy 33 bits.
example : (encodeSS [1, 2, 4, 8] 15).length = 33 := by decide +kernel
-- Non-canonical blocks (non-empty, ending in `false`) and malformed inputs do not parse.
#guard decodeSS (delimit [false] ++ delimit [true]) = none
#guard decodeSS (delimit [true] ++ delimit [true, false]) = none
#guard decodeSS [] = none && decodeSS [true] = none && decodeSS [true, true] = none
#guard decodeSS (delimit [true] ++ [true]) = none
#guard decodeSS (delimit [true] ++ [true, false, true]) = none

-- `ssCheck` with masks matches a brute-force sublist search.
#guard (List.range 16).all fun t => checkMatches [3, 5, 6] t
#guard (List.range 6).all fun t => checkMatches [0, 2, 0, 3] t
#guard checkMatches [] 0 && checkMatches [] 1 && checkMatches [7, 1] 8

-- Masks choose by position; missing bits are `false`, extra bits are ignored.
#guard ssCheck (encodeSS [3, 5, 6] 11) [false, true, true]
#guard !ssCheck (encodeSS [3, 5, 6] 11) [true, true, false]
#guard ssCheck (encodeSS [3, 5, 6] 3) [true]
#guard ssCheck (encodeSS [3, 5, 6] 0) []
#guard ssCheck (encodeSS [3, 5, 6] 9) [true, false, true, true, true]

-- The machine: every mask on small instances, including `t = 0` and no numbers.
#guard agreesAll [3, 5, 6] 11 && agreesAll [3, 5, 6] 9 && agreesAll [3, 5, 6] 14
#guard agreesAll [3, 5, 6] 0 && agreesAll [3, 5, 6] 4 && agreesAll [3, 5, 6] 15
#guard agreesAll [] 0 && agreesAll [] 1
-- Zero numbers (empty blocks) anywhere, and target `0`.
#guard agreesAll [0, 2, 0] 2 && agreesAll [0, 2, 0] 0 && agreesAll [0] 0 && agreesAll [0] 1
-- Carries across several positions, and sums longer than every number.
#guard agreesAll [7, 1] 8 && agreesAll [15, 17] 32 && agreesAll [255, 1] 256
#guard agreesAll [1, 1, 1, 1] 4 && agreesAll [1, 1, 1, 1] 3 && agreesAll [6, 3, 5] 14
#guard agreesAll [255, 1] 255 && agreesAll [255, 1] 0
#guard ssCheck (encodeSS [255, 1] 256) [true, true] && agrees (encodeSS [255, 1] 256) [true, true]

-- Short and long masks.
#guard agrees (encodeSS [3, 5, 6] 3) [true] && agrees (encodeSS [3, 5, 6] 0) []
#guard agrees (encodeSS [3, 5, 6] 8) [true, true] && agrees (encodeSS [3, 5, 6] 5) [false, true]
#guard agrees (encodeSS [3, 5, 6] 9) [true, false, true, true, true]

-- Non-canonical blocks: in the target, in a chosen number, in a skipped number.
#guard agrees (delimit [false] ++ delimit [true]) [true]
#guard agrees (delimit [true, false] ++ delimit [true]) [true]
#guard agrees (delimit [true] ++ delimit [true, false]) [true]
#guard agrees (delimit [true] ++ delimit [true, false]) [false]
#guard agrees (delimit [true] ++ delimit [true] ++ delimit [false]) [true, true]

-- Malformed inputs: empty, a lone `true`, an unterminated target or number, a dangling bit.
#guard agrees [] [] && agrees [true] [] && agrees [true, true] [true]
#guard agrees [true, false, true] [] && agrees (delimit [true] ++ [true]) [true]
#guard agrees (delimit [true] ++ [true, true, true]) [true]
#guard agrees (delimit [true] ++ [true]) [false]
#guard agrees (delimit [true] ++ [true, true, true]) [false]

-- One copy of `3` cannot be used twice: every mask, of every length, is rejected.
example : ∀ w : List Bool, ssCheck (encodeSS [3] 6) w = false := by
  intro w
  rw [Bool.eq_false_iff, ne_eq, ssCheck_encode]
  rcases w with _ | ⟨b, w⟩
  · decide
  · cases b <;> simp [pick]

-- The numbers of an instance are never more than the bits of its word, so a mask as long as the
-- word can address every number.
example (as : List ℕ) (t : ℕ) : as.length ≤ (encodeSS as t).length := by
  rw [encodeSS, List.length_append]
  exact le_add_left (length_le_flatMap as)

-- A word that does not decode is a no-instance, whatever the mask.
example {x : List Bool} (h : decodeSS x = none) : subsetSumDec x = false := by
  rw [Bool.eq_false_iff, ne_eq, subsetSumDec_iff]
  rintro ⟨w, -, hw⟩
  simp [ssCheck, h] at hw

-- An accepted mask of any length certifies a yes-instance: bits past the last number are
-- ignored, so the mask's prefix as long as the word is accepted too, which is the bounded
-- certificate `subsetSumDec_iff` asks for.
example (x w : List Bool) (h : ssCheck x w = true) : subsetSumDec x = true := by
  rw [subsetSumDec_iff]
  refine ⟨w.take x.length, by simp, ?_⟩
  unfold ssCheck at h ⊢
  split at h
  · rename_i as t hd
    have hx := decodeSS_eq_some.1 hd
    have hlen : as.length ≤ x.length := by
      rw [← hx, encodeSS, List.length_append]
      exact le_add_left (length_le_flatMap as)
    have key : ∀ (as : List ℕ) (w : List Bool) (n : ℕ), as.length ≤ n →
        pick as (w.take n) = pick as w := by
      intro as
      induction as with
      | nil => intro w n _; rfl
      | cons a as ih =>
        intro w n hn
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
        cases w with
        | nil => simp [pick]
        | cons b w =>
          have hw := ih w n (by simp at hn; omega)
          cases b <;> simp [pick, List.take_succ_cons, hw]
    simpa [key as w x.length hlen] using h
  · exact absurd h (by simp)

end Cslib.Complexity.Karp.SSVerify.Tests
