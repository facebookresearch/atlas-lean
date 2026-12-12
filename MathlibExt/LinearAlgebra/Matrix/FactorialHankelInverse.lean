/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Rat
public import MathlibExt.LinearAlgebra.Matrix.Hankel
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Habermann's inverse for the factorial Hankel matrix

The inverse is an integer matrix with a finite binomial sum for each entry. Two binomial
sums reduce its product with the factorial Hankel matrix to the identity. The inner sum is a
finite difference along a diagonal of Pascal's triangle. The outer sum is a Chu–Vandermonde
convolution at opposite upper indices, so it vanishes off the diagonal.
-/

open Matrix Finset

namespace Matrix

/-- **Hankel matrix of reciprocal factorials.**

The entry at one-based indices $i,j$ is $1/(i+j-1)!$. On zero-based indices the generating
sequence is $1/(t+1)!$, so the first row begins with $1,1/2,1/6$.

Source: K. Habermann, *An explicit formula for the inverse of a factorial Hankel matrix*,
Australasian Journal of Combinatorics 79 (2021), part 2, 250–255, read in
[arXiv:1808.02880v2, §1, p. 1](https://arxiv.org/pdf/1808.02880v2#page=1). -/
@[expose] public def factorialHankel (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  hankelFin n fun t ↦ ((t + 1).factorial : ℚ)⁻¹

/-- **Habermann's signed integer formula for the inverse factorial Hankel matrix.**

For size $n=N+1$ and zero-based indices $i,j$, the $(i,j)$ entry is
$$(-1)^{N+i+j}i!(j+1)!\binom Ni\binom{N+j+1}{j+1}
\sum_{k=0}^i\binom{N-i+k}{j}\binom{N+k}{k}.$$

Source: K. Habermann, *An explicit formula for the inverse of a factorial Hankel matrix*,
Australasian Journal of Combinatorics 79 (2021), part 2, 250–255, read in
[arXiv:1808.02880v2, Theorem 1.1, p. 1](https://arxiv.org/pdf/1808.02880v2#page=1).
This is the displayed formula with the indices shifted from one to zero. -/
@[expose] public def factorialHankelInv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦
    let N := n - 1
    (-1 : ℤ) ^ (N + i.val + j.val) * i.val.factorial * (j.val + 1).factorial *
      N.choose i.val * (N + j.val + 1).choose (j.val + 1) *
      ∑ k ∈ range (i.val + 1), (((N - i.val + k).choose j.val : ℕ) : ℤ) * (N + k).choose k

namespace FactorialHankel

private def entry (N i j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (N + i + j) * i.factorial * (j + 1).factorial * (N.choose i) *
    ((N + j + 1).choose (j + 1)) *
    ∑ k ∈ range (i + 1), (((N - i + k).choose j : ℕ) : ℤ) * ((N + k).choose k)

private def A (N l j : ℕ) : ℚ := ((j + 1).factorial : ℚ) * ((N + j + 1).choose (j + 1)) *
  ((j + l + 1).factorial : ℚ)⁻¹

private def scale (N l : ℕ) : ℚ := ((N - l).factorial : ℚ) / (N.factorial : ℚ)

private def Cq (b k : ℕ) : ℚ := b.choose k

/- Vandermonde's identity at the opposite upper indices `-(N + 1)` and `N + 1`. -/
private theorem neg_convolution (N r : ℕ) :
    (∑ k ∈ Finset.range (r + 1), (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (r - k)) =
      if r = 0 then 1 else 0 := by
  have hneg (k : ℕ) : Ring.choose (-((N + 1 : ℕ) : ℚ)) k = (-1 : ℚ) ^ k * Cq (N + k) k := by
    rw [Ring.choose_neg, show ((N + 1 : ℕ) : ℚ) + k - 1 = ((N + k : ℕ) : ℚ) by push_cast; ring,
      Ring.choose_natCast, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
    rfl
  have h := Ring.add_choose_eq r (Commute.all (-((N + 1 : ℕ) : ℚ)) ((N + 1 : ℕ) : ℚ))
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [neg_add_cancel, Ring.choose_zero_ite, hneg, Ring.choose_natCast, Cq] using h.symm

/- Complementing the last binomial coefficient reduces the sum to the
assumed convolution at `i - l`; above the diagonal every term vanishes. -/
private theorem delta_sum {N i l : ℕ} (hi : i ≤ N)
    (hc : ∀ N r : ℕ, (∑ k ∈ range (r + 1),
      (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (r - k)) = if r = 0 then 1 else 0) :
    (∑ k ∈ range (i + 1),
      (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (l + 1 + (N - i + k))) =
      if i = l then 1 else 0 := by
  let f (k : ℕ) := (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (l + 1 + (N - i + k))
  change (∑ k ∈ range (i + 1), f k) = _
  have vanish {k : ℕ} (hk : i < l + k) : f k = 0 := by
    have h : N + 1 < l + 1 + (N - i + k) := by omega
    simp [f, Cq, Nat.choose_eq_zero_of_lt h]
  by_cases hli : l ≤ i
  · calc
      _ = ∑ k ∈ range (i - l + 1), f k := by
        symm
        apply sum_subset (range_mono (by omega))
        intro k _ hk
        simp only [mem_range, not_lt] at hk
        exact vanish (by omega)
      _ = ∑ k ∈ range (i - l + 1), (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (i - l - k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        have h : Cq (N + 1) (l + 1 + (N - i + k)) = Cq (N + 1) (i - l - k) := by
          unfold Cq
          exact_mod_cast Nat.choose_symm_of_eq_add (n := N + 1)
            (a := l + 1 + (N - i + k)) (b := i - l - k) (by omega)
        simp only [f, h]
      _ = if i - l = 0 then 1 else 0 := hc N (i - l)
      _ = _ := by simp only [Nat.sub_eq_zero_iff_le, show i ≤ l ↔ i = l by omega]
  · simp only [show i ≠ l by omega, ite_false]
    exact sum_eq_zero fun k _ ↦ vanish (by omega)

private lemma cq_pascal (n k : ℕ) : Cq (n + 1) (k + 1) = Cq n k + Cq n (k + 1) := by
  simp [Cq, Nat.choose_succ_succ']

private lemma sum_pascal (a : ℕ) (f : ℕ → ℚ) :
    (∑ j ∈ range (a + 2), Cq (a + 1) j * f j) =
      ∑ j ∈ range (a + 1), Cq a j * (f j + f (j + 1)) := by
  have h := sum_range_succ' (fun j ↦ Cq a j * f j) (a + 1)
  rw [sum_range_succ] at h
  have htop : Cq a (a + 1) = 0 := by simp [Cq, Nat.choose_succ_self]
  simp only [htop, zero_mul, add_zero] at h
  rw [sum_range_succ']
  simp only [cq_pascal, add_mul, mul_add, sum_add_distrib]
  have hz : Cq (a + 1) 0 = Cq a 0 := by simp [Cq]
  rw [hz]
  linarith only [h]

private lemma diagonal_step (b c j : ℕ) :
    (-1 : ℚ) ^ j * Cq (b + j) (c + j) + (-1 : ℚ) ^ (j + 1) * Cq (b + (j + 1)) (c + (j + 1)) =
      -((-1 : ℚ) ^ j * Cq (b + j) ((c + 1) + j)) := by
  rw [Nat.add_right_comm c 1 j, ← Nat.add_assoc b j 1, ← Nat.add_assoc c j 1, cq_pascal, pow_succ]
  ring

private lemma difference_sum_self (a b c : ℕ) :
    (∑ j ∈ range (a + 1), Cq a j * ((-1 : ℚ) ^ j * Cq (b + j) (c + j))) =
      (-1 : ℚ) ^ a * Cq b (c + a) := by
  induction a generalizing c with
  | zero => simp [Cq]
  | succ a ih =>
    rw [sum_pascal]
    simp only [diagonal_step, mul_neg, sum_neg_distrib]
    rw [ih, pow_succ, Nat.add_right_comm c 1 a]
    simp [Nat.add_assoc]

/- The signed binomial sum takes the `a`-th finite difference along a diagonal of Pascal's triangle.
Terms beyond `a` vanish, so any upper limit `N ≥ a` gives the same value. -/
private theorem difference_sum {N a : ℕ} (ha : a ≤ N) (b c : ℕ) :
    (∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq a j * Cq (b + j) (c + j)) =
      (-1 : ℚ) ^ a * Cq b (c + a) := by
  calc
    _ = ∑ j ∈ range (a + 1), (-1 : ℚ) ^ j * Cq a j * Cq (b + j) (c + j) := by
      symm
      apply sum_subset (range_mono (Nat.succ_le_succ ha))
      intro j _ hj
      have haj : a < j := by simp only [mem_range] at hj; omega
      simp [Cq, Nat.choose_eq_zero_of_lt haj]
    _ = _ := by simpa only [mul_left_comm, mul_assoc] using difference_sum_self a b c

/- The factorial ratio in `A` is a scaled binomial coefficient. -/
private theorem A_eq {N l : ℕ} (hl : l ≤ N) (j : ℕ) :
    A N l j = scale N l * Cq (N + 1 + j) (l + 1 + j) := by
  unfold A scale Cq
  rw [show N + j + 1 = N + 1 + j by omega, show j + l + 1 = l + 1 + j by omega]
  rw [Nat.cast_choose ℚ (show j + 1 ≤ N + 1 + j by omega),
    Nat.cast_choose ℚ (show l + 1 + j ≤ N + 1 + j by omega),
    show N + 1 + j - (j + 1) = N by omega,
    show N + 1 + j - (l + 1 + j) = N - l by omega]
  have hf (n : ℕ) : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hf]

/- On the diagonal the factorial, binomial coefficient, and scale cancel. -/
private theorem prefactor_diag {N i : ℕ} (hi : i ≤ N) :
    (i.factorial : ℚ) * Cq N i * scale N i = 1 := by
  calc
    _ = ((N.choose i * i.factorial * (N - i).factorial : ℕ) : ℚ) / (N.factorial : ℚ) := by
      unfold Cq scale
      push_cast
      ring
    _ = 1 := by rw [Nat.choose_mul_factorial_mul_factorial hi, div_self (by positivity)]

/- Expand the matrix product and collect the terms with the same binomial index `k`. -/
private theorem expand_MH {N : ℕ} (i l : Fin (N + 1)) :
    ((factorialHankelInv (N + 1)).map (Int.castRingHom ℚ) * factorialHankel (N + 1)) i l =
      ((-1 : ℚ) ^ (N + i.val) * i.val.factorial * Cq N i.val) *
        ∑ k ∈ range (i.val + 1), Cq (N + k) k *
          ∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq (N - i.val + k) j * A N l.val j := by
  let c := (-1 : ℚ) ^ (N + i.val) * i.val.factorial * Cq N i.val
  let t (j k : ℕ) := (-1 : ℚ) ^ j * Cq (N - i.val + k) j * A N l.val j
  calc
    _ = ∑ j ∈ range (N + 1), ∑ k ∈ range (i.val + 1), c * (Cq (N + k) k * t j k) := by
      rw [Matrix.mul_apply]
      let f (j : ℕ) := (entry N i.val j : ℚ) * ((j + l.val + 1).factorial : ℚ)⁻¹
      change (∑ j : Fin (N + 1), f j.val) = _
      rw [Fin.sum_univ_eq_sum_range f]
      apply sum_congr rfl
      intro j _
      simp only [f, entry, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast, pow_add (-1 : ℚ) (N + i.val) j, c, t, Cq, A]
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro k _
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← mul_sum]
      rfl

private theorem inner_sum {N i l k : ℕ} (hi : i ≤ N) (hk : k ≤ i)
    (ha : ∀ j, A N l j = scale N l * Cq (N + 1 + j) (l + 1 + j))
    (hbin : ∀ a ≤ N, ∀ b c, (∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq a j * Cq (b + j) (c + j)) =
      (-1 : ℚ) ^ a * Cq b (c + a)) :
    (∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq (N - i + k) j * A N l j) =
      scale N l * ((-1 : ℚ) ^ (N - i + k) * Cq (N + 1) (l + 1 + (N - i + k))) := by
  rw [← hbin (N - i + k) (by omega) (N + 1) (l + 1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [ha]
  ring

private theorem assemble_entry {N i l : ℕ} (hi : i ≤ N)
    (hin : ∀ k ≤ i, (∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq (N - i + k) j * A N l j) =
        scale N l * ((-1 : ℚ) ^ (N - i + k) * Cq (N + 1) (l + 1 + (N - i + k))))
    (hd : (∑ k ∈ range (i + 1), (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (l + 1 + (N - i + k))) =
      if i = l then 1 else 0)
    (hdiag : (i.factorial : ℚ) * Cq N i * scale N i = 1) :
    ((-1 : ℚ) ^ (N + i) * i.factorial * Cq N i) *
      (∑ k ∈ range (i + 1), Cq (N + k) k *
        ∑ j ∈ range (N + 1), (-1 : ℚ) ^ j * Cq (N - i + k) j * A N l j) =
      if i = l then 1 else 0 := by
  have hsign (k : ℕ) : (-1 : ℚ) ^ (N + i) * (-1) ^ (N - i + k) = (-1) ^ k := by
    rw [← pow_add, show N + i + (N - i + k) = 2 * N + k by omega, pow_add, pow_mul]
    norm_num
  calc
    _ = (i.factorial * Cq N i * scale N l) *
        ∑ k ∈ range (i + 1), (-1 : ℚ) ^ k * Cq (N + k) k * Cq (N + 1) (l + 1 + (N - i + k)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hin k (by have := Finset.mem_range.mp hk; omega)]
      linear_combination (i.factorial * Cq N i * Cq (N + k) k * scale N l *
        Cq (N + 1) (l + 1 + (N - i + k))) * hsign k
    _ = _ := by rw [hd]; split_ifs with h <;> simp_all

/-- **The factorial Hankel matrix has Habermann's integer two-sided inverse.**

For each positive size, $H$ is the Hankel matrix of reciprocal factorials and $M$ is the
explicit integer binomial-sum matrix. Over the rationals both $HM$ and $MH$ are the identity.

Source: K. Habermann, *An explicit formula for the inverse of a factorial Hankel matrix*,
Australasian Journal of Combinatorics 79 (2021), part 2, 250–255, read in
[arXiv:1808.02880v2, Theorem 1.1, p. 1](https://arxiv.org/pdf/1808.02880v2#page=1).
The source takes positive sizes; the empty case is proved here. -/
public theorem integer_inverse (n : ℕ) :
    factorialHankel n * (factorialHankelInv n).map (Int.castRingHom ℚ) = 1 ∧
      (factorialHankelInv n).map (Int.castRingHom ℚ) * factorialHankel n = 1 := by
  cases n with
  | zero => exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  | succ N =>
    have hleft : (factorialHankelInv (N + 1)).map (Int.castRingHom ℚ) * factorialHankel (N + 1) =
        1 := by
      ext i l
      rw [expand_MH, Matrix.one_apply]
      have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
      have hl : l.val ≤ N := Nat.le_of_lt_succ l.isLt
      have res := assemble_entry (l := l.val) hi
        (fun k hk ↦ inner_sum hi hk (A_eq hl) (fun _ h b c ↦ difference_sum h b c))
        (delta_sum hi neg_convolution) (prefactor_diag hi)
      simpa only [Fin.val_inj] using res
    exact ⟨mul_eq_one_comm.mp hleft, hleft⟩

end FactorialHankel

end Matrix
