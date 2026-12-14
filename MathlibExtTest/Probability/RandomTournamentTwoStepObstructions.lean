/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomTournamentTwoStepObstructions
import Mathlib.Tactic.NormNum

/-! # Exhaustive two-step obstruction census on six tournament labels -/

open Finset MathlibExt.Probability.RandomTournamentTwoStepObstructions
namespace MathlibExtTest.RandomTournamentTwoStepObstructions

-- Bit k represents the orientation with 15-bit code k. For coordinate i, the
-- one-bits alternate in blocks of length 2^i. Dividing the all-ones word by
-- 2^(2^i)+1 selects the low halves; shifting selects the high halves.
private def universeBits := 2 ^ (32768 : ℕ) - 1
private def low (width : ℕ) := universeBits / (2 ^ width + 1)
private def plane (i : ℕ) := low (2 ^ i) <<< (2 ^ i)

private def edgeBits (i j : ℕ) :=
  if i < j then plane (j * (j - 1) / 2 + i)
  else if j < i then universeBits ^^^ plane (i * (i - 1) / 2 + j) else 0

-- Start with b beating a and remove every tournament having a two-step path a→x→b.
private def missingBits (a b : ℕ) := if a = b then 0 else
  (List.range 6).foldl (fun s x ↦ s &&& (universeBits ^^^ (edgeBits a x &&& edgeBits x b)))
    (edgeBits b a)

-- A second construction describes the meaning of a plane without division of bit masks:
-- adding a bit duplicates the old truth table below and above the new midpoint.
private def duplicate : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, i =>
    let h := 2 ^ m
    if i = m then (2 ^ h - 1) <<< h else duplicate m i ||| (duplicate m i <<< h)

private lemma duplicate_spec (m i : ℕ) (hi : i < m) (w : ℕ) :
    (duplicate m i).testBit w = (decide (w < 2 ^ m) && w.testBit i) := by
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    by_cases e : i = m
    · subst i
      rw [duplicate, ite_eq_left rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h : w < 2 ^ m
      · simp [Nat.testBit_lt_two_pow h, Nat.not_le.mpr h]
      · by_cases g : w < 2 ^ (m + 1)
        · have l : w - 2 ^ m < 2 ^ m := by rw [pow_succ] at g; omega
          simp [Nat.le_of_not_gt h, g, l, Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
            (Nat.le_of_not_gt h) g]
        · have l : ¬w - 2 ^ m < 2 ^ m := by rw [pow_succ] at g; omega
          simp [l, g]
    · have lt : i < m := by omega
      rw [duplicate, ite_eq_right e, Nat.testBit_or, Nat.testBit_shiftLeft, ih lt, ih lt]
      by_cases l : w < 2 ^ m
      · have b : w < 2 ^ (m + 1) := by rw [pow_succ]; omega
        simp [l, b, Nat.not_le.mpr l]
      · have eq : (w - 2 ^ m).testBit i = w.testBit i := by
          nth_rw 2 [← Nat.add_sub_of_le (Nat.le_of_not_gt l)]
          exact (Nat.testBit_two_pow_add_gt lt _).symm
        have range : w - 2 ^ m < 2 ^ m ↔ w < 2 ^ (m + 1) := by rw [pow_succ]; omega
        simp [eq, l, Nat.le_of_not_gt l, range]

private theorem plane_eq : ∀ i : Fin 15, plane i.val = duplicate 15 i.val := by decide +kernel

private def tournamentAt (w : ℕ) := ofBits (n := 6) (fun e ↦
  w.testBit (e.1.val * (e.1.val - 1) / 2 + e.2.val))

private lemma edge_spec (w : Fin 32768) (a b : Fin 6) :
    (edgeBits a.val b.val).testBit w.val = (tournamentAt w.val).edge a b := by
  have fit : ∀ i j : Fin 6, i < j → j.val * (j.val - 1) / 2 + i.val < 15 := by decide +kernel
  have read (k : ℕ) (h : k < 15) : (plane k).testBit w.val = w.val.testBit k := by
    rw [plane_eq ⟨k, h⟩, duplicate_spec 15 k h, decide_eq_true (show w.val < 2 ^ 15 from w.isLt)]
    rfl
  have all : universeBits.testBit w.val = true := by
    rw [universeBits, Nat.testBit_two_pow_sub_one]; exact decide_eq_true w.isLt
  by_cases lo : a.val < b.val
  · simp only [edgeBits, tournamentAt, ofBits, ite_eq_left lo, dite_eq_left lo, read _ (fit a b lo)]
  · by_cases hi : b.val < a.val
    · simp only [edgeBits, tournamentAt, ofBits, ite_eq_right lo, dite_eq_right lo, ite_eq_left hi,
        dite_eq_left hi, Nat.testBit_xor, all, read _ (fit b a hi), Bool.true_xor]
    · simp only [edgeBits, tournamentAt, ofBits, ite_eq_right lo, dite_eq_right lo, ite_eq_right hi,
        dite_eq_right hi, Nat.zero_testBit]

private lemma missing_spec (w : Fin 32768) (a b : Fin 6) :
    (missingBits a.val b.val).testBit w.val = true ↔ Missing (tournamentAt w.val) a b := by
  let t := tournamentAt w.val
  have all : universeBits.testBit w.val = true := by
    rw [universeBits, Nat.testBit_two_pow_sub_one]; exact decide_eq_true w.isLt
  have path (xs : List ℕ) (r : ℕ) :
      (xs.foldl (fun s x ↦ s &&& (universeBits ^^^ (edgeBits a x &&& edgeBits x b))) r).testBit
        w.val = true ↔ r.testBit w.val = true ∧ ∀ x ∈ xs,
          (edgeBits a x).testBit w.val = true → (edgeBits x b).testBit w.val = false := by
    induction xs generalizing r with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, Nat.testBit_and, Nat.testBit_xor, all, Bool.and_eq_true,
        List.forall_mem_cons]
      cases (edgeBits a x).testBit w.val <;> cases (edgeBits x b).testBit w.val <;> simp
  by_cases eq : a = b
  · subst b; simp [missingBits, Missing]
  · rw [missingBits, ite_eq_right (Fin.val_ne_of_ne eq), path, edge_spec]
    constructor
    · rintro ⟨ba, h⟩
      refine ⟨eq, by simp [t.flip a b eq, ba, t], fun x hx ↦ ?_⟩
      simpa only [edge_spec] using h x.val (List.mem_range.mpr x.isLt) ((edge_spec w a x).trans hx)
    · rintro ⟨_, ab, h⟩
      refine ⟨by simp [(tournamentAt w.val).flip b a (Ne.symm eq), ab], fun x hx e ↦ ?_⟩
      let j : Fin 6 := ⟨x, List.mem_range.mp hx⟩
      exact (edge_spec w j b).trans (h j ((edge_spec w a j).symm.trans e))

-- Add one indicator to a bit-sliced binary counter. Each bit position is a separate
-- tournament, so carries go to the next plane, never to the neighboring tournament.
private def addPlane (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: bs => (a ^^^ b) :: (if a &&& b = 0 then bs else addPlane (a &&& b) bs)

private def totals := (List.range 6).foldl (fun bs a ↦
  (List.range 6).foldl (fun cs b ↦ addPlane (missingBits a b) cs) bs) []

private def layer (bs : List ℕ) (j : ℕ) := bs.zipIdx.foldl (fun s (b, i) ↦
  s &&& (if j.testBit i then b else universeBits ^^^ b)) universeBits

-- Sum neighboring blocks of equal length. After 15 doublings the sole block
-- holds the population count of all 32,768 truth values.
private def population (x : ℕ) := (List.range 15).foldl (fun s j ↦
  let h := 2 ^ j
  (s &&& low h) + ((s >>> h) &&& low h)) x

private def forks (out : Bool) := (List.range 6).foldl (fun anyFork a ↦
  let bits := (List.range 6).map (fun b ↦ if out then missingBits a b else missingBits b a)
  let counts := bits.foldl (fun (seen, twice) v ↦ (seen ||| v, twice ||| (seen &&& v))) (0, 0)
  anyFork ||| counts.2) 0

example : (List.range 16).map (fun j ↦ population (layer totals j)) =
    [1680, 3360, 5040, 4320, 3600, 2208, 4320, 1440, 2880, 80, 2160, 0, 960, 0, 0, 720] := by
  decide +kernel

example :
    (population (layer totals 2 &&& forks true), population (layer totals 2 &&& forks false)) =
    (1440, 1440) := by decide +kernel

example : let a := missingBits 0 1
    [population a, population (a &&& missingBits 0 2),
     population (missingBits 1 0 &&& missingBits 2 0), population (a &&& missingBits 1 2),
     population (a &&& missingBits 2 3)] = [5184, 2000, 2000, 512, 972] := by decide +kernel

-- On a transitive tournament all 15 downward pairs fail; on the directed three-cycle
-- every ordered pair of distinct labels is reached within two steps.
example : (obstructions (ofBits (n := 6) (fun _ ↦ true))).card = 15 := by decide +kernel
example : (obstructions (ofBits (n := 3) (fun e ↦ !(e.1 == 2 && e.2.val == 0)))).card = 0 := by
  decide +kernel

example : probability 6 (fun t ↦ Missing t 0 1) = 81 / 512 := by
  rw [single_pair _ _ (by decide)]; norm_num
example : probability 6 (fun t ↦ Missing t 0 1 ∧ Missing t 0 2) = 125 / 2048 := by
  rw [(fixed_fork 0 1 2 (by decide) (by decide) (by decide)).1]; norm_num

-- Both directions on the same pair admit the two constant comparison columns, but the
-- marked tournament itself cannot realize the two obstructions at once.
example : ((univ : Finset (Fin 2 → Bool)).filter (fun f =>
    (f 0 = true → f 1 = true) ∧ (f 1 = true → f 0 = true))).card = 2 := by decide +kernel

example {V : Type*} (t : Tournament V) (a b : V) : ¬(Missing t a b ∧ Missing t b a) := by
  rintro ⟨ab, ba⟩
  have yes := ((missing_iff t a b).mp ab).1
  have no : t.edge b a = false := ba.2.1
  simp [no] at yes

end MathlibExtTest.RandomTournamentTwoStepObstructions
