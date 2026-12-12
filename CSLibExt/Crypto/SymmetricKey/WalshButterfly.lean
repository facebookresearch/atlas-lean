/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrix
public import Mathlib.Data.Nat.Bitwise

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Integer Walsh butterflies in natural index order

The block recursion gives each stage, the signed character-sum formula for its output, and
an exact integer inner-product identity. Applying it to a component sign yields the requested
unnormalized Walsh column, without an input or output permutation.
-/

public section

namespace Cslib.Crypto.SymmetricKey.PilingUp


/-- **Unnormalized signed butterfly coefficient of a block.** A depth-$t$ block starts at
$b$ and contains $2^t$ consecutive integer samples. In its natural-order row $u$, the top
input half is subtracted exactly when bit $t-1$ of $u$ is set. There is no normalization.

Source: Carlet, [*Boolean Functions for Cryptography and Coding Theory*, §2.3, pp. 71–72](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=71),
fast Fourier-Hadamard algorithm and Figure 2.1. -/
@[expose] def blockCoefficient (x : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, b, _ => x b
  | t + 1, b, u => blockCoefficient x t b u + (if u.testBit t then -1 else 1) *
      blockCoefficient x t (b + 2 ^ t) u

/-- **Walsh sign in natural binary order.** Each shared set bit in the low $t$ coordinates
contributes a minus sign, so the product is the sign of the binary inner product.

Source: Carlet, [§2.3, equation (2.29), p. 71](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=71),
for the signed character kernel. -/
@[expose] def walshCharacter (t u j : ℕ) : ℤ :=
  ∏ k ∈ Finset.range t, if u.testBit k && j.testBit k then (-1 : ℤ) else 1

private theorem high_shift (t u j : ℕ) : walshCharacter t u (2 ^ t + j) = walshCharacter t u j := by
  unfold walshCharacter; apply Finset.prod_congr rfl
  intro k hk; rw [Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hk)]

private theorem shift_row (x : ℕ → ℤ) (t b u : ℕ) :
    blockCoefficient x t b (2 ^ t + u) = blockCoefficient x t b u := by
  suffices agree : ∀ d b i j, (∀ k < d, i.testBit k = j.testBit k) →
      blockCoefficient x d b i = blockCoefficient x d b j by
    exact agree _ _ _ _ fun _ hk => Nat.testBit_two_pow_add_gt hk _
  intro d; induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro b i j h
    have low : ∀ k < d, i.testBit k = j.testBit k := fun k hk => h k (Nat.lt_succ_of_lt hk)
    simp only [blockCoefficient, h d (Nat.lt_succ_self _), ih b i j low, ih (b + 2 ^ d) i j low]

/-- **Each butterfly block is its signed Walsh sum.** After $t$ layers, row $u$ equals
the sum of each sample in the block times its binary character sign. Both the input and
frequency indices use the same coordinate order. The formula also covers the size-one block.

Source: Carlet, [§2.3, equation (2.29) and fast Fourier-Hadamard algorithm, pp. 71–72](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=71). -/
theorem blockCoefficient_eq_sum (x : ℕ → ℤ) (t b u : ℕ) :
    blockCoefficient x t b u = ∑ j ∈ Finset.range (2 ^ t), walshCharacter t u j * x (b + j) := by
  induction t generalizing b with
  | zero => simp [blockCoefficient, walshCharacter]
  | succ t ih =>
    rw [pow_succ, Nat.mul_two, Finset.sum_range_add, blockCoefficient, ih b, ih (b + 2 ^ t),
      Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j hj
      simp [walshCharacter, Finset.prod_range_succ, Nat.testBit_lt_two_pow (Finset.mem_range.mp hj)]
    · apply Finset.sum_congr rfl; intro j hj
      have sign : walshCharacter (t + 1) u (2 ^ t + j) =
          walshCharacter t u j * (if u.testBit t then -1 else 1) := by
        rw [walshCharacter, Finset.prod_range_succ]; change walshCharacter t u (2 ^ t + j) * _ = _
        rw [high_shift, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (Finset.mem_range.mp hj)]
        simp
      rw [sign, Nat.add_assoc]; ring

private def stage (t : ℕ) (x : ℕ → ℤ) (i : ℕ) :=
  blockCoefficient x t (i - i % 2 ^ t) (i % 2 ^ t)

private theorem stage_at (t : ℕ) (x : ℕ → ℤ) (b j : ℕ) (hb : 2 ^ t ∣ b) (hj : j < 2 ^ t) :
    stage t x (b + j) = blockCoefficient x t b j := by
  have e : (b + j) % 2 ^ t = j := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hb, Nat.zero_add, Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt hj]
  simp [stage, e]

private theorem stage_step (t : ℕ) (x : ℕ → ℤ) (b j : ℕ) (hb : 2 * 2 ^ t ∣ b) (hj : j < 2 ^ t) :
    stage (t + 1) x (b + j) = stage t x (b + j) + stage t x (b + j + 2 ^ t) ∧
    stage (t + 1) x (b + j + 2 ^ t) = stage t x (b + j) - stage t x (b + j + 2 ^ t) := by
  have big : 2 ^ (t + 1) ∣ b := by simpa [pow_succ, Nat.mul_comm] using hb
  have small : 2 ^ t ∣ b := dvd_trans (dvd_mul_left _ _) hb
  have next : 2 ^ t ∣ b + 2 ^ t := dvd_add small (dvd_refl _)
  have bound : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ, Nat.mul_two]
  have e : b + j + 2 ^ t = b + 2 ^ t + j := by omega
  have l := stage_at t x b j small hj
  have r : stage t x (b + j + 2 ^ t) = blockCoefficient x t (b + 2 ^ t) j := by
    rw [e, stage_at t x _ _ next hj]
  have hi : b + j + 2 ^ t = b + (2 ^ t + j) := by omega
  rw [l, r, stage_at (t + 1) x b j big (by omega), hi,
    stage_at (t + 1) x b (2 ^ t + j) big (by omega)]
  simp [blockCoefficient, shift_row, Nat.testBit_lt_two_pow hj, Nat.testBit_two_pow_add_eq,
    sub_eq_add_neg]

private def component (n m : ℕ) (s : (Fin n → Bool) → (Fin m → Bool)) (v : Fin m → Bool)
    (i : ℕ) : ℤ := (-1 : ℤ) ^ (parity v (s fun k => i.testBit k.val)).toNat

/-- **Butterfly algorithm for one component Walsh column.** For positive input and output
widths, a complete lookup table `s` and any output mask `v`, including zero, return a signed
integer array of length `2 ^ n`. Fixed-length arrays are represented by `Fin (2 ^ n) → ℤ`.
Input and output indices both read bit `k` of the index as the coordinate of weight `2 ^ k`.

Initialize `A₀[i] = (-1)^(v · s(i))`. At stage `k < n`, put `h = 2 ^ k`; for every block start
`b` divisible by `2 * h` with `b + 2 * h ≤ 2 ^ n`, and every offset `j < h`, read both entries
from stage `k` and write their sum at `b + j` and their difference at `b + j + h` in stage
`k + 1`. Return stage `n` in natural index order. All operations use exact integers, with no
division, absolute value, bit reversal, or modular reduction. For the one-bit identity lookup
and mask `1`, the initial pair `(1, -1)` becomes `(0, 2)`.

Source: Claude Carlet, *Boolean Functions for Cryptography and Coding Theory*, §2.3,
algorithm “Fast Fourier-Hadamard transform” and Figure 2.1, applied to a component sign:
https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf. -/
def butterflyWalshColumn (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (Fin n → Bool) → (Fin m → Bool)) (v : Fin m → Bool) :
    { out : Fin (2 ^ n) → ℤ //
      ∃ A : Fin (n + 1) → Fin (2 ^ n) → ℤ,
        (∀ i, A 0 i = (-1 : ℤ) ^ (parity v (s (fun k => i.val.testBit k.val))).toNat) ∧
        (∀ (k : Fin n) (b j : ℕ) (p q : Fin (2 ^ n)),
          2 * 2 ^ k.val ∣ b → b + 2 * 2 ^ k.val ≤ 2 ^ n → j < 2 ^ k.val →
          p.val = b + j → q.val = b + j + 2 ^ k.val →
          A k.succ p = A k.castSucc p + A k.castSucc q ∧
          A k.succ q = A k.castSucc p - A k.castSucc q) ∧
        out = A (Fin.last n) } := by
  let x := component n m s v
  refine ⟨fun i => blockCoefficient x n 0 i.val, ?_⟩
  -- The stage certificate is required for tables with at least one input and one output bit.
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  refine ⟨fun t i => stage t.val x i.val, ?_, ?_, ?_⟩
  · intro i; simp [stage, blockCoefficient, x, component, Nat.mod_one]
  · intro k b j p q hb _ hj hp hq
    change stage (k.val + 1) x p.val = stage k.val x p.val + stage k.val x q.val ∧
      stage (k.val + 1) x q.val = stage k.val x p.val - stage k.val x q.val
    rw [hp, hq]; exact stage_step k.val x b j hb hj
  · funext i; simp [stage, Nat.mod_eq_of_lt i.isLt]

/-- **Low-bit factorization of a component Walsh coefficient.** At frequency $u$ the
returned entry is the signed sum of all lookup-table component signs times the natural binary
Walsh character. No bit permutation or scaling is needed to read the returned indices.

Source: Carlet, [§2.3, (2.29) and the fast Fourier-Hadamard algorithm](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=71),
applied to the sign of the selected component. -/
theorem butterflyWalshColumn_eq_sum (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (Fin n → Bool) → (Fin m → Bool)) (v : Fin m → Bool) (u : Fin (2 ^ n)) :
    (butterflyWalshColumn n m hn hm s v).val u = ∑ j ∈ Finset.range (2 ^ n),
      walshCharacter n u.val j * (-1 : ℤ) ^ (parity v (s fun k => j.testBit k.val)).toNat := by
  exact blockCoefficient_eq_sum (component n m s v) n 0 u.val |>.trans (by simp [component])

private abbrev digits (n : ℕ) (i : Fin (2 ^ n)) (k : Fin n) := i.val.testBit k.val
private noncomputable def bitsEquiv (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (digits n) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < n
    · exact congrFun h ⟨k, hk⟩
    · have le : 2 ^ n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le le), Nat.testBit_lt_two_pow (y.isLt.trans_le le)]
    , by simp⟩)
private lemma sign_int (b : Bool) : (-1 : ℝ) ^ b.toNat = bitSign b := by
  cases b <;> norm_num [bitSign]
private lemma character (n : ℕ) (u j : Fin (2 ^ n)) :
    (walshCharacter n u.val j.val : ℝ) = StatMech.Probability.khc_walshChar
      (Finset.univ.filter (fun k => digits n u k)) (digits n j) := by
  classical
  rw [StatMech.Probability.khc_walshChar, Finset.prod_filter]
  unfold walshCharacter
  push_cast
  rw [← Fin.prod_univ_eq_prod_range]; apply Finset.prod_congr rfl; intro i _
  simp only [digits, StatMech.Probability.khc_sign]
  by_cases h : u.val.testBit i.val <;> by_cases g : j.val.testBit i.val <;> simp [h, g]

/-- **Correctness of the component Walsh butterfly algorithm.** For positive input and output
widths, every lookup table and every output mask, slot $i$ of the returned integer column is
$W_s(u_i,v)$, where coordinate $k$ of $u_i$ is bit $k$ of $i$. This signed, unnormalized
entry includes the zero mask; it is neither a rational correlation nor an absolute value.

Source: Carlet, [§2.3.6, p. 90](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=90), defines the vectorial Walsh matrix by taking the
Walsh transform of each component. See [(2.29) and Figure 2.1, pp. 71–72](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=71),
for the signed transform and butterfly stages. -/
theorem butterflyWalshColumn_eq_walshMatrix (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (Fin n → Bool) → Fin m → Bool) (v : Fin m → Bool) (u : Fin (2 ^ n)) :
    (butterflyWalshColumn n m hn hm s v).val u =
      MaskCorrelation.walshMatrix s (fun k => u.val.testBit k.val) v := by
  classical
  have matrix := (MaskCorrelation.signedMaskCorrelationMatrix_spec n m hn hm s (digits n u) v).1
  unfold MaskCorrelation.correlationMatrix StatMech.Probability.khc_fourierCoeff
    StatMech.Probability.bnt_uexp at matrix
  simp only [Matrix.of_apply, Fintype.card_fin] at matrix
  push_cast at matrix
  rw [← (bitsEquiv n).sum_comp] at matrix
  apply Int.cast_injective (α := ℝ)
  rw [butterflyWalshColumn_eq_sum, ← Fin.sum_univ_eq_sum_range]
  push_cast
  have eq := (div_left_inj₀ (by positivity : (2 : ℝ) ^ n ≠ 0)).mp matrix
  rw [eq]; apply Finset.sum_congr rfl; intro i _
  rw [character, sign_int]; exact mul_comm _ _

/-- **Unnormalized butterflies preserve inner products up to the block size.** The sum of
products of two transformed integer blocks is $2^t$ times the sum of the original products.
The two blocks may start anywhere in their respective sample tables.

Source: Carlet, [§2.3, (2.46), p. 79](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=79),
Plancherel's formula. Here it is proved directly for the integer butterfly recursion. -/
theorem blockCoefficient_inner (x y : ℕ → ℤ) (t b c : ℕ) :
    (∑ u ∈ Finset.range (2 ^ t), blockCoefficient x t b u * blockCoefficient y t c u) =
      (2 ^ t : ℤ) * ∑ j ∈ Finset.range (2 ^ t), x (b + j) * y (c + j) := by
  induction t generalizing b c with
  | zero => simp [blockCoefficient]
  | succ t ih =>
    let h := 2 ^ t
    have step (u : ℕ) (hu : u < h) :
        blockCoefficient x (t + 1) b u * blockCoefficient y (t + 1) c u +
          blockCoefficient x (t + 1) b (h + u) * blockCoefficient y (t + 1) c (h + u) =
        2 * (blockCoefficient x t b u * blockCoefficient y t c u) +
          2 * (blockCoefficient x t (b + h) u * blockCoefficient y t (c + h) u) := by
      dsimp only [h] at hu ⊢
      simp only [blockCoefficient, shift_row, Nat.testBit_lt_two_pow hu, Nat.testBit_two_pow_add_eq]
      simp; ring
    rw [show 2 ^ (t + 1) = h + h by dsimp [h]; rw [pow_succ, Nat.mul_two], Finset.sum_range_add,
      Finset.sum_range_add, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun u hu => step u (Finset.mem_range.mp hu)), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ih, ih]
    simp only [h, Nat.add_assoc, pow_succ]; ring

/-- **Squared norm of a signed component column.** Every starting component sign has square
one, including for the zero mask. Consequently the sum of squares in the returned column is
$2^{2n}$, independently of injectivity or balance of the lookup table.

Source: Carlet, [§2.3, Corollary 5 and (2.47)–(2.48), p. 79](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=79),
Parseval's relation for sign-valued functions. -/
theorem butterflyWalshColumn_energy (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : (Fin n → Bool) → (Fin m → Bool)) (v : Fin m → Bool) :
    (∑ u : Fin (2 ^ n), ((butterflyWalshColumn n m hn hm s v).val u) ^ 2) = (2 : ℤ) ^ (2 * n) := by
  let x := component n m s v
  have unit (j) : x j * x j = 1 := by
    dsimp [x, component]; cases parity v (s fun k => j.testBit k.val) <;> decide
  change ∑ u : Fin (2 ^ n), (blockCoefficient x n 0 u.val) ^ 2 = _
  rw [Fin.sum_univ_eq_sum_range (fun u => (blockCoefficient x n 0 u) ^ 2)]
  simp_rw [pow_two (blockCoefficient _ _ _ _)]
  rw [blockCoefficient_inner]; simp only [Nat.zero_add, unit, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]; rw [two_mul, pow_add]

end Cslib.Crypto.SymmetricKey.PilingUp

end
