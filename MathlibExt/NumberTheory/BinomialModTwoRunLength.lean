/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Run length transforms and the companion matrix of a linear recurrence

Following Rampersad and Wiebe, the companion matrix advances the vector of consecutive terms
of a linear recurrence. Its powers recover the sequence from its initial values.
For each natural number $n$, the parity sum of $\binom{n+2k}{2n-k}\binom{n}{k}$ for
$0 \le k \le n$ is the run length transform of the Lucas numbers prepended by $1,1$.
Five carry pairs suffice to process the input from its least significant digit; a zero
resets all surviving carries, and the weights for a run of ones follow the Lucas recurrence.

## References

* Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
  2-Regular Sequences*, INTEGERS 24 (2024), Article A73, pp. 1–17, Definition 1,
  Lemma 1 and Theorem 9 (pp. 9–10).
  https://math.colgate.edu/~integers/y73/y73.pdf
* Édouard Lucas, *Théorie des fonctions numériques simplement périodiques*,
  American Journal of Mathematics 1 (1878), pp. 184–196, 197–240, 289–321.
  We use the single-digit congruence `Choose.choose_modEq_choose_mod_mul_choose_div_nat`;
  the carry argument follows the approach of
  `runLengthTransform_choose_add_three_mul_six_mul_doubled` in
  `MathlibExt.NumberTheory.BinomialParityDoubledRunLength`.
-/

@[expose] public section

namespace MetaMathlibExt

open Matrix

/-- **Run lengths of a digit list.** Given a list $b_1, \dots, b_k$ of natural numbers (binary
digits) and a natural number $c$, this is the list, in order of occurrence, of the lengths of the
maximal runs of $1$s in the sequence consisting of $c$ ones followed by $b_1, \dots, b_k$, where
every digit other than $1$ ends a run.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Definition 1. -/
public def bitRunLengths : List ℕ → ℕ → List ℕ
  | [], c => if c = 0 then [] else [c]
  | b :: bs, c =>
    if b = 1 then bitRunLengths bs (c + 1)
    else if c = 0 then bitRunLengths bs 0 else c :: bitRunLengths bs 0

-- Computation after the remaining digits are exhausted.
public theorem bit_run_lengths_nil (c : ℕ) :
    bitRunLengths [] c = if c = 0 then [] else [c] := rfl

-- Computation when there is a digit left to read.
public theorem bit_run_lengths_cons (b : ℕ) (bs : List ℕ) (c : ℕ) :
    bitRunLengths (b :: bs) c =
      if b = 1 then bitRunLengths bs (c + 1)
      else if c = 0 then bitRunLengths bs 0 else c :: bitRunLengths bs 0 := rfl

/-- **Binary run lengths.** For a natural number $n$, the binary run lengths of $n$ form the list
of the lengths of the maximal runs of $1$s in the binary expansion of $n$, in the order in which
the runs occur when the digits are read from the least significant one. This is the paper's list
$\mathcal{L}(n)$, whose order does not matter there; for $n = 0$ the list is empty.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Definition 1. -/
public def binaryRunLengths (n : ℕ) : List ℕ :=
  bitRunLengths (Nat.digits 2 n) 0

-- Compute the run lengths by reading the base-two digits from least significant to most.
public theorem binary_run_lengths_eq (n : ℕ) :
    binaryRunLengths n = bitRunLengths (Nat.digits 2 n) 0 := rfl

/-- **Run length transform.** For a sequence $S : \mathbb{N} \to \mathbb{Z}$, the run length
transform of $S$ is the sequence $T : \mathbb{N} \to \mathbb{Z}$ given by
$T(n) = \prod_{\ell \in \mathcal{L}(n)} S(\ell)$, where $\mathcal{L}(n)$ is the list of the
lengths of the maximal runs of $1$s in the binary expansion of $n$, so that each run contributes
one factor.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Definition 1. -/
public def runLengthTransform (S : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((binaryRunLengths n).map S).prod

-- Compute the transform as the product over the binary run lengths.
public theorem run_length_transform_eq (S : ℕ → ℤ) (n : ℕ) :
    runLengthTransform S n = ((binaryRunLengths n).map S).prod := rfl

/- The run length transform is the product over the runs in the binary digit list. -/
public theorem runLengthTransform_eq_prod (S : ℕ → ℤ) (n : ℕ) :
    runLengthTransform S n = ((bitRunLengths (Nat.digits 2 n) 0).map S).prod := rfl

/- On an empty list, only a nonempty pending run is emitted. -/
public theorem bitRunLengths_nil (c : ℕ) :
    bitRunLengths [] c = if c = 0 then [] else [c] := rfl

/- A one extends the pending run; any other digit ends it. -/
public theorem bitRunLengths_cons (b : ℕ) (bs : List ℕ) (c : ℕ) :
    bitRunLengths (b :: bs) c =
      if b = 1 then bitRunLengths bs (c + 1)
      else if c = 0 then bitRunLengths bs 0 else c :: bitRunLengths bs 0 := rfl

/-- **Run length transform at zero.** For every sequence $S : \mathbb{N} \to \mathbb{Z}$, the run
length transform of $S$ takes the value $1$ at $0$, since $0$ has no runs of $1$s in binary.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Definition 1. -/
public theorem runLengthTransform_zero (S : ℕ → ℤ) : runLengthTransform S 0 = 1 := by
  simp [runLengthTransform, binaryRunLengths, bitRunLengths]

/-- **Run length transform at eleven.** For every sequence $S : \mathbb{N} \to \mathbb{Z}$, the run
length transform $T$ of $S$ satisfies $T(11) = S(1) S(2)$: in binary $11$ is $1011$, whose maximal
runs of $1$s have lengths $2$ and $1$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, example after Definition 1. -/
public theorem runLengthTransform_eleven (S : ℕ → ℤ) : runLengthTransform S 11 = S 1 * S 2 := by
  have hd : Nat.digits 2 11 = [1, 1, 0, 1] := by norm_num
  have h : binaryRunLengths 11 = [2, 1] := by
    rw [binaryRunLengths, hd]
    decide
  rw [runLengthTransform, h]
  simp [mul_comm]

-- The initial column already contains S(0), so the matrix identity holds for any S(0).
set_option linter.unusedVariables false in
/-- **Linear recurrences via powers of the companion matrix.** Let $r$ be a natural number, let
$d_0, \dots, d_r$ be integers, and let $S : \mathbb{N} \to \mathbb{Z}$ satisfy $S(0) = 1$ and
$S(m + 1) = d_0 S(m) + d_1 S(m - 1) + \dots + d_r S(m - r)$ for every $m \ge r$. Let $\gamma(1)$
be the $(r + 1) \times (r + 1)$ integer matrix with rows and columns indexed by $0, \dots, r$
whose row $i < r$ has a $1$ in column $i + 1$ and zeros elsewhere, and whose last row is
$(d_r, d_{r-1}, \dots, d_0)$. With $v = (1, 0, \dots, 0)$ and $w = (S(0), \dots, S(r))^{T}$,
we have $S(n) = v \, \gamma(1)^n \, w$ for every natural number $n$.

The values $S(1), \dots, S(r)$ are arbitrary.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular Sequences*, INTEGERS 24 (2024), Article A73, Lemma 1. -/
public theorem linearRecurrence_eq_companion_pow (r : ℕ) (d : Fin (r + 1) → ℤ)
    (S : ℕ → ℤ) (hS0 : S 0 = 1)
    (hrec : ∀ m, r ≤ m → S (m + 1) = ∑ i : Fin (r + 1), d i * S (m - i)) (n : ℕ) :
    S n = Pi.single 0 1 ⬝ᵥ
      ((Matrix.of fun i j : Fin (r + 1) =>
          if (i : ℕ) < r then (if (j : ℕ) = i + 1 then 1 else 0) else d (Fin.rev j)) ^ n *ᵥ
        fun i => S i) := by
  set A := Matrix.of _
  have hpow (k : ℕ) :
      A ^ k *ᵥ (fun i => S i) = fun i : Fin (r + 1) => S (k + i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih]
      funext i
      rw [mulVec_apply_eq_sum]
      by_cases hi : (i : ℕ) < r
      · let j : Fin (r + 1) := ⟨i + 1, by omega⟩
        have hj (t : Fin (r + 1)) : (t : ℕ) = i + 1 ↔ t = j :=
          (Fin.ext_iff (a := t) (b := j)).symm
        simp [A, hi, hj, ite_mul, j, Nat.add_assoc, Nat.add_comm 1]
      · have hlast : k + 1 + (i : ℕ) = k + r + 1 := by omega
        simp only [A, of_apply, ite_eq_right hi]
        rw [hlast, hrec (k + r) (by omega)]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        congr 2
        omega
  simp [hpow]

-- The offsets u and v are the carries in the top and bottom entries, respectively.
private def lucasParityTerm (n k u v : ℕ) : ℕ :=
  ((n + 2 * k + u).choose (2 * n - k + v) * n.choose k) % 2

-- When the low chosen bit is allowed, subtraction does not borrow from the higher digits.
private theorem lucasParityTerm_step (n k u v a b : ℕ) (hk : k ≤ n) (ha : a < 2) (hb : b < 2) :
    lucasParityTerm (2 * n + a) (2 * k + b) u v =
      if b ≤ a ∧ (2 * a - b + v) % 2 ≤ (a + 2 * b + u) % 2 then
        lucasParityTerm n k ((a + 2 * b + u) / 2) ((2 * a - b + v) / 2)
      else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have digit (q r x y : ℕ) : (2 * q + r).choose (2 * x + y) ≡
      (r % 2).choose (y % 2) * (q + r / 2).choose (x + y / 2) [MOD 2] := by
    simpa only [show (2 * q + r) % 2 = r % 2 by omega,
      show (2 * x + y) % 2 = y % 2 by omega,
      show (2 * q + r) / 2 = q + r / 2 by omega,
      show (2 * x + y) / 2 = x + y / 2 by omega] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
        (n := 2 * q + r) (k := 2 * x + y))
  have input := digit n a k b
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
    Nat.add_zero, Nat.add_zero] at input
  by_cases hba : b ≤ a
  · have carry := digit (n + 2 * k) (a + 2 * b + u) (2 * n - k) (2 * a - b + v)
    have ht : 2 * n + a + 2 * (2 * k + b) + u = 2 * (n + 2 * k) + (a + 2 * b + u) :=
      by omega
    have hb' : 2 * (2 * n + a) - (2 * k + b) + v = 2 * (2 * n - k) + (2 * a - b + v) :=
      by omega
    unfold lucasParityTerm
    rw [ht, hb']
    rw [show _ % 2 = _ % 2 from carry.mul input]
    have hchoose (x y : ℕ) (hx : x < 2) (hy : y < 2) : x.choose y = if y ≤ x then 1 else 0 := by
      interval_cases x <;> interval_cases y <;> decide
    rw [hchoose a b ha hb, hchoose _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
    by_cases h : (2 * a - b + v) % 2 ≤ (a + 2 * b + u) % 2 <;> simp [hba, h]
  · have hinvalid : a < b := by omega
    have hz : (2 * n + a).choose (2 * k + b) % 2 = 0 := by
      simpa [Nat.choose_eq_zero_of_lt hinvalid] using (show _ % 2 = _ % 2 from input)
    rw [ite_eq_right (fun h => hba h.1), lucasParityTerm,
      Nat.mul_mod _ ((2 * n + a).choose (2 * k + b)) 2, hz, mul_zero, Nat.zero_mod]

private def lucasParityCount (n u v : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (lucasParityTerm n k u v : ℤ)

private theorem lucasParityCount_step (n u v a : ℕ) (ha : a < 2) :
    lucasParityCount (2 * n + a) u v =
      (if v % 2 ≤ (a + u) % 2 then lucasParityCount n ((a + u) / 2) ((2 * a + v) / 2) else 0) +
      (if a = 1 ∧ (1 + v) % 2 ≤ (3 + u) % 2 then
        lucasParityCount n ((3 + u) / 2) ((1 + v) / 2) else 0) := by
  let f (k : ℕ) : ℤ := lucasParityTerm (2 * n + a) k u v
  have padded : ∑ k ∈ Finset.range (2 * n + a + 1), f k =
      ∑ k : Fin ((n + 1) * 2), f k := by
    rw [Fin.sum_univ_eq_sum_range]
    rcases (show a = 0 ∨ a = 1 by omega) with h | h
    · have hpad : f (2 * n + 1) = 0 := by
        simp [f, h, lucasParityTerm]
      rw [h, Nat.add_zero, show (n + 1) * 2 = (2 * n + 1) + 1 by omega,
        Finset.sum_range_succ f (2 * n + 1), hpad, add_zero]
    · rw [h, show 2 * n + 1 + 1 = (n + 1) * 2 by omega]
  change ∑ k ∈ Finset.range (2 * n + a + 1), f k = _
  let e : Fin (n + 1) × Fin 2 ≃ Fin ((n + 1) * 2) := finProdFinEquiv
  rw [padded, ← e.sum_comp (fun k => f k), Fintype.sum_prod_type]
  simp only [e, finProdFinEquiv_apply_val, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    Nat.zero_add, Nat.add_comm 1, Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => f (2 * k)),
    Fin.sum_univ_eq_sum_range (fun k => f (2 * k + 1))]
  have h0 (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      f (2 * k) = if v % 2 ≤ (a + u) % 2 then
        (lucasParityTerm n k ((a + u) / 2) ((2 * a + v) / 2) : ℤ) else 0 := by
    have parity : (2 * a + v) % 2 = v % 2 := by omega
    simpa [f, parity, apply_ite] using
      congrArg (fun x : ℕ => (x : ℤ))
        (lucasParityTerm_step n k u v a 0 (by simpa using hk) ha (by decide))
  have h1 (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      f (2 * k + 1) = if a = 1 ∧ (1 + v) % 2 ≤ (3 + u) % 2 then
        (lucasParityTerm n k ((3 + u) / 2) ((1 + v) / 2) : ℤ) else 0 := by
    have step := congrArg (fun x : ℕ => (x : ℤ))
      (lucasParityTerm_step n k u v a 1 (by simpa using hk) ha (by decide))
    rcases (show a = 0 ∨ a = 1 by omega) with h | h <;>
      simpa [f, h, apply_ite] using step
  rw [Finset.sum_congr rfl h0, Finset.sum_congr rfl h1]
  simp only [lucasParityCount, Finset.sum_ite_irrel, Finset.sum_const_zero, Nat.add_comm 1]

private def lucasRunWeight (c : ℕ) : ℤ :=
  if c < 2 then 1 else (lucasNumber (c - 2) : ℤ)

-- In order A, B, C, D, E, the carry pairs are (0,0), (0,1), (1,0), (1,1), (2,1).
-- The row after zero ones is A; after one it is B+C. After c+2 ones the B coefficient
-- is 1, the D coefficient is L(c), and the E coefficient is L(c+1)-1.
private def lucasOutput (n : ℕ) : ℕ → ℤ
  | 0 => lucasParityCount n 0 0
  | 1 => lucasParityCount n 0 1 + lucasParityCount n 1 0
  | c + 2 => lucasParityCount n 0 1 + lucasNumber c * lucasParityCount n 1 1 +
      ((lucasNumber (c + 1) : ℤ) - 1) * lucasParityCount n 2 1

private theorem lucasOutput_zero (c : ℕ) : lucasOutput 0 c = lucasRunWeight c := by
  have h : lucasParityCount 0 0 0 = 1 ∧ lucasParityCount 0 0 1 = 0 ∧
      lucasParityCount 0 1 0 = 1 ∧ lucasParityCount 0 1 1 = 1 ∧ lucasParityCount 0 2 1 = 0 := by
    decide
  obtain ⟨hA, hB, hC, hD, hE⟩ := h
  obtain _ | _ | c := c <;> simp [lucasOutput, lucasRunWeight, hA, hB, hC, hD, hE]

-- A zero digit kills the B and E states and sends all other states back to A.
private theorem lucasOutput_even (n c : ℕ) :
    lucasOutput (2 * n) c = lucasRunWeight c * lucasOutput n 0 := by
  have step (u v : ℕ) := lucasParityCount_step n u v 0 (by decide)
  simp only [Nat.add_zero] at step
  obtain _ | _ | c := c <;>
    simp only [lucasOutput, lucasRunWeight, step] <;> norm_num

-- On a one, the transitions are A→B+C, B→B+D, C→D, D→E, E→D+E.
private theorem lucasOutput_odd (n c : ℕ) : lucasOutput (2 * n + 1) c = lucasOutput n (c + 1) := by
  obtain _ | _ | c := c <;>
    simp only [lucasOutput, lucasParityCount_step n _ _ 1 (by decide)] <;>
    norm_num [lucasNumber_zero, lucasNumber_one, lucasNumber_add_two] <;> ring

private theorem lucasOutput_eq_prod (n c : ℕ) : lucasOutput n c =
    ((bitRunLengths (Nat.digits 2 n) c).map lucasRunWeight).prod := by
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [lucasOutput_zero]
      by_cases hc : c = 0 <;> simp [bitRunLengths_nil, lucasRunWeight, hc]
    let m := n / 2
    let a := n % 2
    have hm : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    rw [Nat.digits_def' (by decide : 2 ≤ 2) (Nat.pos_of_ne_zero hn)]
    change lucasOutput n c = ((bitRunLengths (a :: Nat.digits 2 m) c).map lucasRunWeight).prod
    rcases (show a = 0 ∨ a = 1 by dsimp [a]; omega) with h | h
    · have he : n = 2 * m := by dsimp [m, a] at *; omega
      rw [he, lucasOutput_even, h, bitRunLengths_cons, ih m hm 0]
      by_cases hc : c = 0 <;> simp [hc, lucasRunWeight]
    · have ho : n = 2 * m + 1 := by dsimp [m, a] at *; omega
      rw [ho, lucasOutput_odd, h, bitRunLengths_cons, ite_eq_left rfl, ih m hm (c + 1)]

/-- **Sum of $\binom{n+2k}{2n-k}\binom{n}{k} \bmod 2$ as a run length transform.** For every
natural number $n$, the sum $\sum_{k=0}^{n} \bigl(\binom{n+2k}{2n-k}\binom{n}{k} \bmod 2\bigr)$
equals the value at $n$ of the run length transform of the sequence $S$ with $S(0) = S(1) = 1$
and $S(i) = L_{i-2}$ for $i \ge 2$, where $L_0 = 2, L_1 = 1, L_2 = 3, \dots$ are the Lucas
numbers; that is, $S$ is $1, 1, 2, 1, 3, 4, 7, 11, \dots$.

Source: Narad Rampersad and Max Wiebe, *Sums of Products of Binomial Coefficients Mod 2 and
2-Regular
Sequences*, INTEGERS 24 (2024), Article A73, Theorem 9. -/
public theorem runLengthTransform_choose_add_two_mul_two_mul_sub_lucas (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 1), ((n + 2 * k).choose (2 * n - k) * n.choose k) % 2 : ℕ) : ℤ) =
      runLengthTransform (fun i => if i < 2 then 1 else (lucasNumber (i - 2) : ℤ)) n := by
  change _ = runLengthTransform lucasRunWeight n
  rw [Nat.cast_sum, runLengthTransform_eq_prod, ← lucasOutput_eq_prod n 0, lucasOutput,
    lucasParityCount]
  apply Finset.sum_congr rfl
  intro k _
  simp only [lucasParityTerm, add_zero]

end MetaMathlibExt
