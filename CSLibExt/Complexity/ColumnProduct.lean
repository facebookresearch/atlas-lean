/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Checking a binary product without storing the partial product

Sweep the result columns from low to high. For each column scan all pairs of input positions,
accumulating one only when their indices name this column and both bits are set. A pair scan
is slower than the usual diagonal scan but has particularly simple address and space bounds.
-/

@[expose] public section

namespace Cslib.Complexity.ColumnProduct

open Finset
private def digit (x : List Bool) (i : ℕ) := (x[i]?.getD false).toNat
private theorem digit_le (x : List Bool) (i : ℕ) : digit x i ≤ 1 := by
  unfold digit; cases x[i]?.getD false <;> decide
private theorem digit_zero {x : List Bool} {i : ℕ} (h : x.length ≤ i) : digit x i = 0 := by
  simp [digit,List.getElem?_eq_none h]

/-- **Unsigned value of a low-bit-first input.**
For a bit word $x$, sum its digits with weights starting at $2^0$ on the left. The empty word
represents zero; high zero padding does not alter the value. This value specifies the language
and is not computed by the product checker.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.2, Example 4.7, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text states the logarithmic-space membership and leaves its verification to the reader.
The low-bit-first value and padding conventions are defined here. -/
@[no_expose] def number (x : List Bool) : ℕ := ∑ i ∈ range x.length, digit x i * 2^i

private def term (x y : List Bool) (k i j : ℕ) := if i+j = k then digit x i * digit y j else 0
private def row (x y : List Bool) (k i : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | j+1, a => row x y k i j (a + term x y k i j)
private def rows (x y : List Bool) (k : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | i+1, a => rows x y k i (row x y k i y.length a)
private def col (x y : List Bool) (k : ℕ) := rows x y k x.length 0
private theorem row_eq (x y : List Bool) (k i j a : ℕ) :
    row x y k i j a = a + ∑ l ∈ range j, term x y k i l := by
  induction j generalizing a with
  | zero => simp [row]
  | succ j ih => simp [row,ih,sum_range_succ]; omega
private theorem rows_eq (x y : List Bool) (k i a : ℕ) :
    rows x y k i a = a + ∑ l ∈ range i, ∑ j ∈ range y.length, term x y k l j := by
  induction i generalizing a with
  | zero => simp [rows]
  | succ i ih => simp [rows,ih,row_eq,sum_range_succ]; omega
private theorem col_eq (x y : List Bool) (k) :
    col x y k = ∑ i ∈ range x.length, ∑ j ∈ range y.length, term x y k i j := by
  simp [col,rows_eq]
private theorem mass (x y : List Bool) (d : ℕ) (hd : x.length + y.length ≤ d) :
    ∑ k ∈ range d, col x y k * 2^k = number x * number y := by
  rw [number,number,sum_mul]; simp only [col_eq,sum_mul,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro i hi
  rw [sum_comm]; apply sum_congr rfl; intro j hj
  have mem : i+j ∈ range d := mem_range.mpr (by
    have := mem_range.mp hi; have := mem_range.mp hj; omega)
  simp only [term,ite_mul,zero_mul,sum_ite_eq,mem,ite_true,pow_add]; ring

private def width (x y z : List Bool) := max (x.length+y.length) z.length
private def sweep (x y z : List Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, c => c == 0
  | left+1, k, c => let t := c + col x y k
                    if t%2 = digit z k then sweep x y z left (k+1) (t/2) else false
private def series (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | d+1,k => f k + 2*series f d (k+1)
private theorem sweep_iff (x y z : List Bool) (d k c) : sweep x y z d k c = true ↔
    c + series (col x y) d k = series (digit z) d k := by
  induction d generalizing k c with
  | zero => simp [sweep,series]
  | succ d ih =>
    simp only [sweep,series]; split_ifs with eq
    · rw [ih]; have := Nat.mod_add_div (c+col x y k) 2; omega
    · simp only [false_iff]; intro bad; apply eq
      have m := congrArg (· % 2) bad
      have bit := digit_le z k
      simpa [Nat.add_assoc,Nat.add_mod,Nat.mod_eq_of_lt (show digit z k < 2 by omega)] using m
private theorem series_sum (f : ℕ → ℕ) (d k) : series f d k = ∑ i ∈ range d, f (k+i)*2^i := by
  induction d generalizing k with
  | zero => simp [series]
  | succ d ih =>
    rw [series,ih,sum_range_succ',mul_sum]; simp only [Nat.add_zero,pow_zero,mul_one]
    rw [Nat.add_comm]; apply congrArg (· + f k); apply sum_congr rfl
    intro i _; rw [pow_succ,show k+1+i = k+(i+1) by omega]; ring
private theorem padded (z : List Bool) (d : ℕ) (h : z.length ≤ d) :
    ∑ i ∈ range d, digit z i * 2^i = number z := by
  unfold number; symm; apply sum_subset (range_mono h)
  intro i hi out; rw [digit_zero (by simpa using out),zero_mul]

/-- **Column-by-column binary multiplication decision.**
On three read-only low-bit-first words $x,y,z$, decide whether $z$ represents the product.
Scan through the larger of the summed operand widths and the proposed result width. Treat
missing bits as zero, reject at the first mismatch and require a zero final carry. The scan
uses counters and a carry; it never constructs either input integer or its whole product.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.2, Example 4.7, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text states the logarithmic-space membership and leaves its verification to the reader.
The indexed column scan is constructed here. -/
@[no_expose] def check (x y z : List Bool) : Bool := sweep x y z (width x y z) 0 0

/-- **The column scan recognizes exactly the multiplication triples.**
For arbitrary little-endian inputs, including empty operands, short products and redundant
high zero bits, the verdict is true exactly when the third unsigned value equals the product
of the first two. Carries are propagated between columns, not truncated at the operand width.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.2, Example 4.7, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text states the logarithmic-space membership and leaves its verification to the reader.
The correctness result here also covers noncanonical representations and zero extension. -/
theorem check_correct (x y z : List Bool) :
    check x y z = true ↔ number x * number y = number z := by
  simp only [check,sweep_iff,Nat.zero_add,series_sum]
  simp only [mass x y _ (le_max_left ..),padded z _ (le_max_right ..),width]

private theorem term_le (x y : List Bool) (k i j : ℕ) : term x y k i j ≤ 1 := by
  unfold term; split_ifs
  · simpa using Nat.mul_le_mul (digit_le x i) (digit_le y j)
  · decide
private theorem row_bound (x y : List Bool) (k i j a : ℕ) : row x y k i j a ≤ a+j := by
  rw [row_eq]; have h := sum_le_sum (s := range j) (fun l _ => term_le x y k i l)
  simpa using h
private theorem rows_bound (x y : List Bool) (k i a : ℕ) : rows x y k i a ≤ a+i*y.length := by
  rw [rows_eq]; have h (l : ℕ) := sum_le_sum (s := range y.length) (fun j _ => term_le x y k l j)
  have hh := sum_le_sum (s := range i) (fun l _ => h l); simpa using hh

private abbrev Reg (p : ℕ) := Fin (p+1)
private def store (p v : ℕ) : Reg p := ⟨min v p,by omega⟩
private def boundedRow (x y : List Bool) (p k i : ℕ) : ℕ → Reg p → Reg p
  | 0, a => a
  | j+1, a => boundedRow x y p k i j (store p (a.val + term x y k i j))
private def boundedRows (x y : List Bool) (p k : ℕ) : ℕ → Reg p → Reg p
  | 0, a => a
  | i+1, a => boundedRows x y p k i (boundedRow x y p k i y.length a)
private theorem boundedRow_eq (x y : List Bool) (p k i j : ℕ) (a : Reg p) (h : a.val + j ≤ p) :
    (boundedRow x y p k i j a).val = row x y k i j a.val := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    rw [boundedRow,row,ih]; all_goals have := term_le x y k i j
    · simp [store,min_eq_left (show a.val + term x y k i j ≤ p by omega)]
    · dsimp [store]; omega
private theorem boundedRows_eq (x y : List Bool) (p k i : ℕ) (a : Reg p)
    (h : a.val + i * y.length ≤ p) : (boundedRows x y p k i a).val = rows x y k i a.val := by
  induction i generalizing a with
  | zero => rfl
  | succ i ih =>
    rw [Nat.succ_mul] at h
    have eq := boundedRow_eq x y p k i y.length a (by omega)
    rw [boundedRows,rows,ih,eq]; rw [eq]; have := row_bound x y k i y.length a.val; omega
private def boundedSweep (x y z : List Bool) (p : ℕ) : ℕ → ℕ → Reg p → Bool
  | 0,_,c => c.val == 0
  | d+1,k,c => let t := c.val + (boundedRows x y p k x.length 0).val
               if t%2 = digit z k then boundedSweep x y z p d (k+1) (store p (t/2)) else false
private theorem sweep_refines (x y z : List Bool) (d k : ℕ) (c : Reg (x.length * y.length)) :
    boundedSweep x y z (x.length*y.length) d k c = sweep x y z d k c.val := by
  induction d generalizing k c with
  | zero => rfl
  | succ d ih =>
    have eq : (boundedRows x y (x.length*y.length) k x.length 0).val = col x y k :=
      boundedRows_eq _ _ _ _ _ _ (by simp)
    have colLe := rows_bound x y k x.length 0
    have hc : c.val ≤ x.length*y.length := by have := c.isLt; omega
    have cc : col x y k ≤ x.length*y.length := by simpa [col] using colLe
    have le : (c.val+col x y k)/2 ≤ x.length*y.length := by omega
    simp only [boundedSweep,sweep,eq,ih,store,min_eq_left le]

/-- **Product checker with a finite carry and partial-sum register.**
For input words $x,y,z$, store each running column count and the carry in the inclusive range
from zero to $|x||y|$. Saturating writes make the register transition total. The refinement
proof shows that no necessary bit is lost on the scan started at zero.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.2, Example 4.7, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text states the logarithmic-space membership and leaves its verification to the reader.
The bounded-register implementation for this encoding is defined here. -/
@[no_expose] def boundedCheck (x y z : List Bool) : Bool :=
  boundedSweep x y z (x.length*y.length) (width x y z) 0 0

/-- **The finite-register checker recognizes multiplication in logarithmic work width.**
For inputs of total length $N$, the finite-register verdict agrees with unsigned multiplication.
Every column index up to the scan width, every operand index, and even the unreduced sum of
two legal accumulator values fit below $2^{2\lceil\log_2(N+2)\rceil+2}$. The tail loops use a
fixed number of such counters; the inputs are read-only and are not included in work storage.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.2, Example 4.7, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text states the logarithmic-space membership and leaves its verification to the reader.
The explicit register width and correctness for this indexed implementation are proved here;
no running time or equivalence with a tape-machine class is asserted. -/
theorem space_correct (x y z : List Bool) :
    (boundedCheck x y z = true ↔ number x * number y = number z) ∧
    let B := 2 ^ (2 * Nat.clog 2 (x.length + y.length + z.length + 2) + 2)
    max (x.length + y.length) z.length < B ∧ 2 * (x.length * y.length) < B := by
  constructor
  · unfold boundedCheck; rw [sweep_refines]; exact check_correct ..
  · let n := x.length+y.length+z.length+2
    have hn : n ≤ 2^(Nat.clog 2 n) := Nat.le_pow_clog (by decide) _
    have hp : x.length*y.length ≤ n*n := Nat.mul_le_mul (by dsimp [n]; omega) (by dsimp [n]; omega)
    have big : 2*(n*n)+n < 2^(2*Nat.clog 2 n+2) := by
      rw [pow_add,Nat.mul_comm 2 (Nat.clog 2 n),pow_mul,pow_two]
      have := Nat.one_le_two_pow (n := Nat.clog 2 n); nlinarith [Nat.mul_le_mul hn hn]
    dsimp [n] at *; omega

end Cslib.Complexity.ColumnProduct
