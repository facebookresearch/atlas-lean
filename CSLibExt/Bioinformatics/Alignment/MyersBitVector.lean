/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.MinMax
import Mathlib.Data.Set.Insert

/-!
# Myers' bit-vector algorithm for approximate string matching

For a pattern `P` of length `m` and a text `T` of length `n`, the approximate-matching
dynamic-programming matrix `C` (`dp`) has `C[0, j] = 0` (a match may start anywhere in the
text), `C[i, 0] = i`, and the unit-cost edit-distance recurrence
`C[i+1, j+1] = min(C[i, j+1] + 1, C[i+1, j] + 1, C[i, j] + [P_{i+1} ≠ T_{j+1}])`.
The pattern matches with at most `k` differences ending at text position `j` exactly when
`C[m, j] ≤ k`.

**Lemma 1** (Myers 1999; Kärkkäinen 2016, Lemma 3.15). Every vertical delta
`C[i+1, j] - C[i, j]` and every horizontal delta `C[i, j+1] - C[i, j]` lies in `{-1, 0, 1}`.

**Algorithm** (Myers 1999). Encode the vertical deltas of column `j` by two `m`-bit vectors
`Pv` (deltas `+1`) and `Mv` (deltas `-1`), start from `Pv = 1^m`, `Mv = 0^m` and score `m`, and
update them for each text character with a constant number of bitwise operations and one
addition, using the match mask `Eq` of that character (bit `i` set exactly when `P_{i+1}` equals
it). The score `C[m, j]` changes by the top bit of the horizontal deltas, and position `j` is
reported when the score is at most `k`. For `m ≥ 1`, the reported positions are, in increasing
order, exactly the positions `1 ≤ j ≤ n` with `C[m, j] ≤ k` (`myersMatches_eq`); the proof rests
on Lemma 1.

The update below is Myers' column recurrence in the standard formulation (`Xv`, `Xh`, `Ph`, `Mh`
with the carry-propagating addition). Bit vectors are natural numbers below `2^m`, with the sum
and the shifts reduced modulo `2^m`, so a single word of width `m` is modelled. The running-time
claims (`O(1)` word operations per column for `m ≤ w`, `O(n⌈m/w⌉)` overall, and the `O(kn/w)`
expected bound) need a word-RAM cost model and are not stated.

## Main results

* `delta_mem`: **Lemma 1**, for the vertical deltas `dp P T (i+1) j - dp P T i j` with
  `i < |P|` and `j ≤ |T|` and the horizontal deltas `dp P T i (j+1) - dp P T i j` with
  `i ≤ |P|` and `j < |T|`, taken in `ℤ`.
* `dp_succ_left_le`, `dp_le_succ_left`, `dp_succ_right_le`, `dp_le_succ_right`: the four bounds
  behind it, which hold for all `i` and `j`.
* `myersMatches_eq`: **correctness**: for a nonempty pattern `P`, `myersMatches P T k` lists, in
  increasing order, the positions `1 ≤ j ≤ |T|` with `dp P T |P| j ≤ k`.

## Implementation notes

The upper bounds `dp P T (i+1) j ≤ dp P T i j + 1` and `dp P T i (j+1) ≤ dp P T i j + 1` are
read off the recurrence. Each lower bound then follows by induction on the other index: the
vertical one, `dp P T i j ≤ dp P T (i+1) j + 1`, by induction on `j`, using the horizontal upper
bound; the horizontal one, `dp P T i j ≤ dp P T i (j+1) + 1`, by induction on `i`, using the
vertical upper bound. Only the nonnegativity of the mismatch cost is used.

The correctness proof keeps an invariant of the scan: after the first `j` text characters, bit
`i < m` of `Pv` (of `Mv`) is set exactly when the vertical delta `C[i+1, j] - C[i, j]` is `1`
(is `-1`), and the score is `C[m, j]`. One step preserves it by the cell formulas (Myers 1999,
(4a) and (4b); Kärkkäinen, Lemma 3.18), which need the input deltas of a cell to lie in
`{-1, 0, 1}` (Lemma 1). They give bit `i` of `Xh` as `Eq(i)` or the horizontal delta `-1` above
the cell; by induction on `i`, the carry into bit `i` of `(Eq ∧ Pv) + Pv` is exactly that delta
`-1` (Myers 1999, Lemmas 2 and 3; Kärkkäinen, Lemmas 3.19 and 3.20), which yields Myers' formula
for `Xh`. Only the bits below `m` matter: every operation of `step` computes them from the bits
below `m` of its inputs, so the reductions modulo `2^m` leave them unchanged. The score is read
at bit `m - 1`, the last row, which needs `m ≥ 1`.

## References

* G. Myers, *A fast bit-vector algorithm for approximate string matching based on dynamic
  programming*, J. ACM 46(3) (1999), 395–415, doi:10.1145/316542.316550, Lemma 1 and the
  column-update algorithm with its derivation (Sections 2 and 3, Lemmas 2 and 3).
* J. Kärkkäinen, *String Processing Algorithms*, lecture notes, University of Helsinki,
  Autumn 2016, lecture 7, Lemmas 3.15 and 3.17–3.20 and Algorithm 3.21; lecture 6, Theorem 3.8.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.MyersBitVector

variable {α : Type*} [DecidableEq α]

/-- The approximate-matching dynamic-programming matrix: `dp P T 0 j = 0`,
`dp P T i 0 = i`, and `dp P T (i+1) (j+1)` is the minimum of `dp P T i (j+1) + 1`,
`dp P T (i+1) j + 1` and `dp P T i j` plus `0` if `P[i] = T[j]` and `1` otherwise. -/
def dp (P T : List α) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, 0 => i + 1
  | i + 1, j + 1 =>
    min (min (dp P T i (j + 1) + 1) (dp P T (i + 1) j + 1))
      (dp P T i j + if P[i]? = T[j]? then 0 else 1)
termination_by i j => (i, j)

@[simp]
theorem dp_zero_left (P T : List α) (j : ℕ) : dp P T 0 j = 0 := by
  rw [dp]

@[simp]
theorem dp_zero_right (P T : List α) (i : ℕ) : dp P T i 0 = i := by
  cases i <;> rw [dp]

theorem dp_succ_succ (P T : List α) (i j : ℕ) :
    dp P T (i + 1) (j + 1) =
      min (min (dp P T i (j + 1) + 1) (dp P T (i + 1) j + 1))
        (dp P T i j + if P[i]? = T[j]? then 0 else 1) := by
  rw [dp]

theorem dp_succ_left_le (P T : List α) (i j : ℕ) : dp P T (i + 1) j ≤ dp P T i j + 1 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [dp_succ_succ]
    omega

theorem dp_succ_right_le (P T : List α) (i j : ℕ) : dp P T i (j + 1) ≤ dp P T i j + 1 := by
  cases i with
  | zero => simp
  | succ i =>
    rw [dp_succ_succ]
    omega

theorem dp_le_succ_left (P T : List α) (i j : ℕ) : dp P T i j ≤ dp P T (i + 1) j + 1 := by
  induction j with
  | zero =>
    simp only [dp_zero_right]
    omega
  | succ j ih =>
    have := dp_succ_right_le P T i j
    rw [dp_succ_succ]
    omega

theorem dp_le_succ_right (P T : List α) (i j : ℕ) : dp P T i j ≤ dp P T i (j + 1) + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := dp_succ_left_le P T i j
    rw [dp_succ_succ]
    omega

/-- The match mask of the character `c`: bit `i` is set exactly when `P[i] = c`. -/
def eqMask (P : List α) (c : α) : ℕ :=
  ((List.range P.length).filter fun i => P[i]? = some c).foldr (fun i acc => 2 ^ i + acc) 0

/-- **One column update of the bit-vector algorithm.** For a pattern of length `m`, the update
takes the state `(Pv, Mv, score)` and the match mask `Eq` of the next text character, where
`Eq`, `Pv` and `Mv` are `m`-bit vectors, that is naturals below `2^m`. The update does not reduce
these inputs, so wider ones are outside its contract. With `mask = 2^m - 1` and `¬x = mask ⊕ x`:
`Xv = Eq ∨ Mv`, `Xh = ((((Eq ∧ Pv) + Pv) ∧ mask) ⊕ Pv) ∨ Eq`, `Ph = Mv ∨ ¬(Xh ∨ Pv)`,
`Mh = Pv ∧ Xh`; the score increases by one if bit `m - 1` of `Ph` is set and otherwise
decreases by one if bit `m - 1` of `Mh` is set; then `Ph` and `Mh` are shifted left by one
(without carry-in, since `C[0, j] = 0`) and reduced modulo `2^m`, and the new state is
`Pv' = Mh ∨ ¬(Xv ∨ Ph)`, `Mv' = Ph ∧ Xv`, again `m`-bit vectors. -/
def step (m Eq : ℕ) (s : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let mask := 2 ^ m - 1
  let Pv := s.1
  let Mv := s.2.1
  let Xv := Eq ||| Mv
  let Xh := ((((Eq &&& Pv) + Pv) &&& mask) ^^^ Pv) ||| Eq
  let Ph := Mv ||| (mask ^^^ (Xh ||| Pv))
  let Mh := Pv &&& Xh
  let score := if Ph.testBit (m - 1) then s.2.2 + 1
    else if Mh.testBit (m - 1) then s.2.2 - 1 else s.2.2
  let Ph' := (Ph <<< 1) &&& mask
  let Mh' := (Mh <<< 1) &&& mask
  (Mh' ||| (mask ^^^ (Xv ||| Ph')), Ph' &&& Xv, score)

/-- Scan the remaining text `T`, whose first character is at text position `j + 1`, from the
state `s`, reporting each position whose score after its update is at most `k`. -/
def scan (P : List α) (k : ℤ) : List α → ℕ → ℕ × ℕ × ℤ → List ℕ
  | [], _, _ => []
  | c :: T, j, s =>
    let s' := step P.length (eqMask P c) s
    (if s'.2.2 ≤ k then [j + 1] else []) ++ scan P k T (j + 1) s'

/-- The positions reported by the bit-vector algorithm: start from `Pv = 2^m - 1`, `Mv = 0` and
score `m`, and scan the text from position `1`. -/
def myersMatches (P T : List α) (k : ℤ) : List ℕ :=
  scan P k T 0 (2 ^ P.length - 1, 0, P.length)

/-- **Deltas lie in `{-1, 0, 1}`** (Myers 1999, Lemma 1). For a pattern `P` and a text `T`, every
vertical delta `dp P T (i+1) j - dp P T i j` with `i < |P|` and `j ≤ |T|`, and every horizontal
delta `dp P T i (j+1) - dp P T i j` with `i ≤ |P|` and `j < |T|`, is `-1`, `0` or `1`.

Source: G. Myers, J. ACM 46 (1999) 395-415, Lemma 1.

Source: J. Kärkkäinen, *String Processing Algorithms*, lecture notes, University of Helsinki,
Autumn 2016, lecture 7, Lemma 3.15,
<https://www.cs.helsinki.fi/u/tpkarkka/teach/16-17/SPA/lecture07.pdf>. -/
theorem delta_mem (P T : List α) :
    (∀ i j, i < P.length → j ≤ T.length →
      ((dp P T (i + 1) j : ℤ) - dp P T i j) ∈ ({-1, 0, 1} : Set ℤ)) ∧
    ∀ i j, i ≤ P.length → j < T.length →
      ((dp P T i (j + 1) : ℤ) - dp P T i j) ∈ ({-1, 0, 1} : Set ℤ) := by
  refine ⟨fun i j _ _ ↦ ?_, fun i j _ _ ↦ ?_⟩
  · have := dp_succ_left_le P T i j
    have := dp_le_succ_left P T i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · have := dp_succ_right_le P T i j
    have := dp_le_succ_right P T i j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

/-! ### Correctness -/

-- Bit `i` of `x + y` is the exclusive or of the bits of `x` and `y` at `i` and of the carry into
-- position `i`, which is set exactly when `2^i ≤ x % 2^i + y % 2^i`.
private theorem testBit_add_eq_xor (x y i : ℕ) :
    (x + y).testBit i =
      (x.testBit i ^^ (y.testBit i ^^ decide (2 ^ i ≤ x % 2 ^ i + y % 2 ^ i))) := by
  have h := BitVec.getLsbD_add (Nat.lt_succ_self i) (BitVec.ofNat (i + 1) x)
    (BitVec.ofNat (i + 1) y)
  rw [← BitVec.ofNat_add] at h
  simp only [BitVec.getLsbD_ofNat, Nat.lt_succ_self, decide_true, Bool.true_and, BitVec.carry,
    BitVec.toNat_ofNat, Bool.toNat_false, Nat.add_zero] at h
  rwa [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ i)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ i))] at h

-- The carry into position `i + 1` of `x + y` is set exactly when at least two of the bits of `x`
-- and `y` at `i` and the carry into position `i` are set.
private theorem carry_succ_iff (x y i : ℕ) :
    2 ^ (i + 1) ≤ x % 2 ^ (i + 1) + y % 2 ^ (i + 1) ↔
      x.testBit i ∧ y.testBit i ∨
        (x.testBit i ∨ y.testBit i) ∧ 2 ^ i ≤ x % 2 ^ i + y % 2 ^ i := by
  have hx := Nat.mod_lt x (Nat.two_pow_pos i)
  have hy := Nat.mod_lt y (Nat.two_pow_pos i)
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.pow_succ, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with hb | hb <;>
  simp only [ha, hb] <;> simp <;> omega

-- Starting the fold of `eqMask` from `a` instead of `0` adds `a` to its result.
private theorem foldr_two_pow_add (L : List ℕ) (a : ℕ) :
    L.foldr (fun i acc ↦ 2 ^ i + acc) a = L.foldr (fun i acc ↦ 2 ^ i + acc) 0 + a := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons, ih]
    omega

-- The sum of `2^i` over the positions `i < n` with `p i` is below `2^n`, and its bit `i` is set
-- exactly when `i < n` and `p i`.
private theorem testBit_foldr_filter_range (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).foldr (fun i acc ↦ 2 ^ i + acc) 0 < 2 ^ n ∧
      ∀ i, (((List.range n).filter p).foldr (fun i acc ↦ 2 ^ i + acc) 0).testBit i =
        (decide (i < n) && p i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hlt, hbit⟩ := ih
    rw [List.range_succ, List.filter_append, List.foldr_append, foldr_two_pow_add]
    set S := ((List.range n).filter p).foldr (fun i acc ↦ 2 ^ i + acc) 0
    have hle : 2 ^ n + S < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
    by_cases hp : p n
    · simp only [List.filter_cons, hp, ↓reduceIte, List.filter_nil, List.foldr_cons,
        List.foldr_nil, Nat.add_zero]
      refine ⟨by omega, fun i ↦ ?_⟩
      rw [Nat.add_comm]
      rcases Nat.lt_trichotomy i n with h | rfl | h
      · rw [Nat.testBit_two_pow_add_gt h, hbit]
        simp [h, Nat.lt_succ_of_lt h]
      · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
        simp [hp]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hle (Nat.pow_le_pow_right (by omega) h))]
        simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        left
        omega
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.foldr_nil, Nat.add_zero]
      refine ⟨by omega, fun i ↦ ?_⟩
      rw [hbit]
      rcases Nat.lt_trichotomy i n with h | rfl | h
      · simp [h, Nat.lt_succ_of_lt h]
      · simp [hp]
      · simp only [show ¬i < n by omega, show ¬i < n + 1 by omega, decide_false, Bool.false_and]

-- Bit `i` of the match mask of `c` is set exactly when `P[i] = c`.
theorem testBit_eqMask (P : List α) (c : α) (i : ℕ) :
    (eqMask P c).testBit i = decide (P[i]? = some c) := by
  rw [eqMask, (testBit_foldr_filter_range _ _).2]
  by_cases h : i < P.length <;> simp [h]

-- One cell of the matrix (Myers 1999, formulas (4a) and (4b); Kärkkäinen, Lemma 3.18): the
-- horizontal and vertical deltas at `(i + 1, j + 1)` from the vertical delta at `(i + 1, j)`, the
-- horizontal delta at `(i, j + 1)` and whether `P[i] = T[j]`. Lemma 1 (`delta_mem`) puts the two
-- input deltas in `{-1, 0, 1}`.
private theorem delta_cell (P T : List α) {i j : ℕ} (hi : i < P.length) (hj : j < T.length) :
    ((dp P T (i + 1) (j + 1) : ℤ) - dp P T (i + 1) j = 1 ↔
        (dp P T (i + 1) j : ℤ) - dp P T i j = -1 ∨
          ¬((P[i]? = T[j]? ∨ (dp P T i (j + 1) : ℤ) - dp P T i j = -1) ∨
            (dp P T (i + 1) j : ℤ) - dp P T i j = 1)) ∧
      ((dp P T (i + 1) (j + 1) : ℤ) - dp P T (i + 1) j = -1 ↔
        (dp P T (i + 1) j : ℤ) - dp P T i j = 1 ∧
          (P[i]? = T[j]? ∨ (dp P T i (j + 1) : ℤ) - dp P T i j = -1)) ∧
      ((dp P T (i + 1) (j + 1) : ℤ) - dp P T i (j + 1) = 1 ↔
        (dp P T i (j + 1) : ℤ) - dp P T i j = -1 ∨
          ¬((P[i]? = T[j]? ∨ (dp P T (i + 1) j : ℤ) - dp P T i j = -1) ∨
            (dp P T i (j + 1) : ℤ) - dp P T i j = 1)) ∧
      ((dp P T (i + 1) (j + 1) : ℤ) - dp P T i (j + 1) = -1 ↔
        (dp P T i (j + 1) : ℤ) - dp P T i j = 1 ∧
          (P[i]? = T[j]? ∨ (dp P T (i + 1) j : ℤ) - dp P T i j = -1)) := by
  have hv := (delta_mem P T).1 i j hi hj.le
  have hh := (delta_mem P T).2 i j hi.le hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv hh
  have hd := dp_succ_succ P T i j
  by_cases heq : P[i]? = T[j]? <;>
    simp only [heq, ↓reduceIte, true_or, false_or, or_false, and_true, not_true_eq_false,
      Nat.add_zero] at hd ⊢ <;>
    omega

-- The state `s` encodes column `j` of the matrix: for `i < |P|`, bit `i` of `Pv` (of `Mv`) is set
-- exactly when the vertical delta `dp P T (i + 1) j - dp P T i j` is `1` (is `-1`), and the score
-- is `dp P T |P| j`.
private def EncodesColumn (P T : List α) (j : ℕ) (s : ℕ × ℕ × ℤ) : Prop :=
  (∀ i < P.length, (s.1.testBit i ↔ (dp P T (i + 1) j : ℤ) - dp P T i j = 1)) ∧
    (∀ i < P.length, (s.2.1.testBit i ↔ (dp P T (i + 1) j : ℤ) - dp P T i j = -1)) ∧
    s.2.2 = dp P T P.length j

private theorem encodesColumn_zero (P T : List α) :
    EncodesColumn P T 0 (2 ^ P.length - 1, 0, P.length) := by
  refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_, ?_⟩
  · simp [hi]
  · simp
  · simp

private theorem encodesColumn_step {P T : List α} (hP : P ≠ []) {j : ℕ} (hj : j < T.length)
    {s : ℕ × ℕ × ℤ} (hs : EncodesColumn P T j s) :
    EncodesColumn P T (j + 1) (step P.length (eqMask P T[j]) s) := by
  obtain ⟨Pv, Mv, sc⟩ := s
  obtain ⟨hPv, hMv, hsc⟩ := hs
  dsimp only at hPv hMv hsc
  have hm : 0 < P.length := List.length_pos_iff.2 hP
  set E := eqMask P T[j] with hEdef
  have hE : ∀ i, (E.testBit i ↔ P[i]? = T[j]?) := by
    intro i
    rw [hEdef, testBit_eqMask, List.getElem?_eq_getElem hj]
    simp
  -- The carry into bit `i` of `(Eq ∧ Pv) + Pv` is the horizontal delta `-1` at `(i, j + 1)`.
  have hC : ∀ i ≤ P.length, (2 ^ i ≤ (E &&& Pv) % 2 ^ i + Pv % 2 ^ i ↔
      (dp P T i (j + 1) : ℤ) - dp P T i j = -1) := by
    intro i hi
    induction i with
    | zero => simp [Nat.mod_one]
    | succ i ih =>
      rw [carry_succ_iff, Nat.testBit_and, ih (by omega), (delta_cell P T (by omega) hj).2.1,
        ← hE i, ← hPv i (by omega)]
      cases E.testBit i <;> cases Pv.testBit i <;> simp
  set Xh := ((((E &&& Pv) + Pv) &&& (2 ^ P.length - 1)) ^^^ Pv) ||| E with hXhdef
  have hXh : ∀ i < P.length,
      (Xh.testBit i ↔ P[i]? = T[j]? ∨ (dp P T i (j + 1) : ℤ) - dp P T i j = -1) := by
    intro i hi
    rw [← hE i, ← hC i hi.le, hXhdef]
    simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      testBit_add_eq_xor, hi, decide_true, Bool.and_true]
    cases E.testBit i <;> cases Pv.testBit i <;> simp
  -- The horizontal deltas at `(i + 1, j + 1)`, and shifted, at `(i, j + 1)`.
  set Ph := Mv ||| ((2 ^ P.length - 1) ^^^ (Xh ||| Pv)) with hPhdef
  set Mh := Pv &&& Xh with hMhdef
  have hPh : ∀ i < P.length,
      (Ph.testBit i ↔ (dp P T (i + 1) (j + 1) : ℤ) - dp P T (i + 1) j = 1) := by
    intro i hi
    rw [(delta_cell P T hi hj).1, ← hXh i hi, ← hMv i hi, ← hPv i hi, hPhdef]
    simp [hi]
  have hMh : ∀ i < P.length,
      (Mh.testBit i ↔ (dp P T (i + 1) (j + 1) : ℤ) - dp P T (i + 1) j = -1) := by
    intro i hi
    rw [(delta_cell P T hi hj).2.1, ← hXh i hi, ← hPv i hi, hMhdef]
    simp
  have hPh' : ∀ i < P.length, (((Ph <<< 1) &&& (2 ^ P.length - 1)).testBit i ↔
      (dp P T i (j + 1) : ℤ) - dp P T i j = 1) := by
    intro i hi
    rcases i with _ | i
    · simp
    · rw [← hPh i (by omega)]
      simp [hi]
  have hMh' : ∀ i < P.length, (((Mh <<< 1) &&& (2 ^ P.length - 1)).testBit i ↔
      (dp P T i (j + 1) : ℤ) - dp P T i j = -1) := by
    intro i hi
    rcases i with _ | i
    · simp
    · rw [← hMh i (by omega)]
      simp [hi]
  set Xv := E ||| Mv with hXvdef
  have hXv : ∀ i < P.length,
      (Xv.testBit i ↔ P[i]? = T[j]? ∨ (dp P T (i + 1) j : ℤ) - dp P T i j = -1) := by
    intro i hi
    rw [hXvdef, ← hE i, ← hMv i hi]
    simp
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · change (((Mh <<< 1) &&& (2 ^ P.length - 1)) |||
      ((2 ^ P.length - 1) ^^^ (Xv ||| ((Ph <<< 1) &&& (2 ^ P.length - 1))))).testBit i ↔ _
    rw [(delta_cell P T hi hj).2.2.1, ← hMh' i hi, ← hXv i hi, ← hPh' i hi, Nat.testBit_or,
      Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
    cases (Mh <<< 1 &&& 2 ^ P.length - 1).testBit i <;> cases Xv.testBit i <;>
      cases (Ph <<< 1 &&& 2 ^ P.length - 1).testBit i <;> simp
  · change (((Ph <<< 1) &&& (2 ^ P.length - 1)) &&& Xv).testBit i ↔ _
    rw [(delta_cell P T hi hj).2.2.2, ← hPh' i hi, ← hXv i hi]
    simp
  · change (if Ph.testBit (P.length - 1) then sc + 1
      else if Mh.testBit (P.length - 1) then sc - 1 else sc) = _
    have h1 := hPh (P.length - 1) (by omega)
    have h2 := hMh (P.length - 1) (by omega)
    rw [Nat.sub_add_cancel hm] at h1 h2
    have hh := (delta_mem P T).2 P.length j le_rfl hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    split_ifs with g1 g2
    · have := h1.1 g1
      omega
    · have := h2.1 g2
      omega
    · have := mt h1.2 g1
      have := mt h2.2 g2
      omega

private theorem scan_eq {P T : List α} (hP : P ≠ []) (k : ℤ) (n : ℕ) :
    ∀ j s, j + n = T.length → EncodesColumn P T j s →
      scan P k (T.drop j) j s =
        (List.range' (j + 1) n).filter fun i ↦ (dp P T P.length i : ℤ) ≤ k := by
  induction n with
  | zero =>
    intro j s h _
    rw [show j = T.length by omega, List.drop_length]
    simp [scan]
  | succ n ih =>
    intro j s h hs
    have hj : j < T.length := by omega
    have hs' := encodesColumn_step hP hj hs
    simp only [List.drop_eq_getElem_cons hj, scan]
    rw [ih (j + 1) _ (by omega) hs', hs'.2.2, List.range'_succ, List.filter_cons]
    by_cases hk : (dp P T P.length (j + 1) : ℤ) ≤ k <;> simp [hk]

/-- **Correctness of the bit-vector algorithm** (Myers 1999). For a nonempty pattern `P`, any text
`T` and any integer threshold `k`, the positions reported by the bit-vector algorithm,
`myersMatches P T k`, are, in increasing order, exactly the text positions `1 ≤ j ≤ |T|` with
`dp P T |P| j ≤ k`.

Source: G. Myers, J. ACM 46 (1999) 395-415, Sections 2 and 3: the algorithm of Section 3.7, which
reports the positions `j` with `C[m, j] ≤ k` (`C` is `dp`), derived from Lemma 1, the cell
formulas (4) and Lemmas 2 and 3.

Source: J. Kärkkäinen, *String Processing Algorithms*, lecture notes, University of Helsinki,
Autumn 2016, lecture 7, Algorithm 3.21 and Lemmas 3.17-3.20 (the algorithm outputs the end
positions of approximate occurrences), with lecture 6, Theorem 3.8 (they are the positions `j`
with `g[m, j] ≤ k`, for the matrix `g` defined there by the recurrence of `dp`),
<https://www.cs.helsinki.fi/u/tpkarkka/teach/16-17/SPA/lecture07.pdf>,
<https://www.cs.helsinki.fi/u/tpkarkka/teach/16-17/SPA/lecture06.pdf>. -/
theorem myersMatches_eq {P : List α} (hP : P ≠ []) (T : List α) (k : ℤ) :
    myersMatches P T k =
      (List.range' 1 T.length).filter fun j ↦ (dp P T P.length j : ℤ) ≤ k := by
  simpa [myersMatches] using scan_eq hP k T.length 0 _ (by omega) (encodesColumn_zero P T)

end Cslib.Bioinformatics.Alignment.MyersBitVector
