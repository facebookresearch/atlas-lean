/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Columns `j` and `j⁻¹` of a repetend table match

For a modulus `n` and a length `L`, the rows of a repetend table are the bases `b` with
`1 ≤ b < n`, `gcd(b, n) = 1` and multiplicative order `L` modulo `n`, and column `j` holds the
digits `⌊b^(j+1)/n⌋ mod b`. If `L > 0`, `j` is coprime to `L`, `j^2 ≢ 1 (mod L)` and
`j j' ≡ 1 (mod L)`, then columns `j` and `j'` are equal as multisets.

Column `L - 1` is its own inverse column: in it, each row `b` has the same digit as the
row `b ^ (L - 1) % n` (`MetaMathlibExt.repetend_last_column_inv_eq`).

For `L > 0`, `orderOf (b : ZMod n) = L`, `j` coprime to `L` and `j j' ≡ 1 (mod L)`, the pointwise
identity equates the digit-formula value at index `j` for `b^x mod n` with the value at index `j'`
for `b^(xj) mod n`. These are entries of the length-`L` table only when the corresponding bases
are rows and the indices are below `L`. The identity holds for every natural `x`, not just those
coprime to `L`. At `n = 0` both expressions are zero by the convention for natural-number division.

## Proof outline

The digit `⌊c^(k+1)/n⌋ mod c` is the long-division digit `⌊c (c^k mod n)/n⌋`. Send a row `b` to
`c = b^j mod n`. Since `j` is prime to `L`, `c` is again a row, and `c^(j') ≡ b^(j j') ≡ b`
(mod `n`), so `c^(j') mod n = b`. Hence the digit of `c` in column `j'` is
`⌊c b/n⌋ = ⌊b (b^j mod n)/n⌋`, the digit of `b` in column `j`. The map `b ↦ b^j mod n` permutes
the rows, with inverse `c ↦ c^(j') mod n`, so the two columns are equal as multisets.

For the pointwise identity with `n > 0`, raising `b^(xj) mod n` to `j'` modulo `n` recovers
`b^x mod n` because `(xj)j' ≡ x (mod L)`. The two digit formulas then have the same product
in the numerator.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
  Article A26, pp. 1–53, Lemma 5 and equation (2), p. 5 (the long-division digit formula);
  Lemma 6, p. 7 (inverse indices); Theorem 2, pp. 7–8, last assertion on p. 8 (the final column).
  https://math.colgate.edu/~integers/z26/z26.pdf#page=8
-/

public section

namespace MetaMathlibExt

/-- The `k`-th base-`c` digit of `1/n` is the long-division digit `⌊c (c^k mod n)/n⌋`. -/
private theorem repetend_column_digit_eq (c k n : ℕ) (hn : 0 < n) :
    c ^ (k + 1) / n % c = c * (c ^ k % n) / n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have h : c ^ (k + 1) = c * (c ^ k % n) + n * (c * (c ^ k / n)) := by
    conv_lhs => rw [pow_succ', ← Nat.mod_add_div (c ^ k) n]
    ring
  rw [h, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  refine Nat.div_lt_of_lt_mul ?_
  rw [Nat.mul_comm n c]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hn) hc

/-- If `k k' ≡ 1 (mod L)`, then `b ↦ b^k mod n` sends a row of the repetend table to a row, and
`c ↦ c^(k') mod n` undoes it. -/
private theorem repetend_column_row_pow_mod {n L k k' b : ℕ} (hkk : k * k' ≡ 1 [MOD L])
    (hb : b ∈ (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L) :
    b ^ k % n ∈ ((Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L) ∧
      (b ^ k % n) ^ k' % n = b := by
  obtain ⟨hb, hcop, hord⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb1, hbn⟩ := Finset.mem_Ico.mp hb
  have hn : 0 < n := by omega
  have hcast : ((b ^ k % n : ℕ) : ZMod n) = (b : ZMod n) ^ k := by
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have hcop' : Nat.Coprime (b ^ k % n) n := by
    have : Nat.Coprime (b ^ k) n := hcop.pow_left k
    unfold Nat.Coprime at this ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm, this]
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ hn⟩, hcop', ?_⟩, ?_⟩
  · -- A residue prime to `n ≥ 2` is not `0`.
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, Nat.coprime_zero_left] at hcop'
    omega
  · -- The power `b^k` has the same order as `b`, since `k` is prime to `L`.
    rw [hcast, Nat.Coprime.orderOf_pow]
    · exact hord
    · rw [hord]
      exact (Nat.coprime_of_mul_modEq_one k' hkk).symm
  · -- `(b^k)^(k') = b^(k k') = b` modulo `n`, and both sides lie in `[0, n)`.
    have hpow : (((b ^ k % n) ^ k' : ℕ) : ZMod n) = (b : ZMod n) := by
      rw [Nat.cast_pow, hcast, ← pow_mul, ← pow_mod_orderOf, hord, hkk, ← hord, pow_mod_orderOf,
        pow_one]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbn] at hpow
    exact hpow

/-!
### Pairing in the final column

If `0 < L`, `b < n` and `b` has order `L` in `ZMod n`, the final-column digit expressions
for `b` and its inverse representative both reduce to `b * (b ^ (L - 1) % n) / n`.
The arithmetic identity includes the degenerate cases `n = 1` and `b = 1`, where both
expressions are zero, without interpreting them as digits of a positional expansion.
-/

/-- **The last column pairs a base with its inverse.** Let $n$ and $L \ge 1$ be natural numbers
and let $b < n$ have multiplicative order $L$ modulo $n$. Put $b' = b^{L-1} \bmod n$, the inverse
of $b$ modulo $n$. Then $b$ and $b'$ have the same digit in column $L - 1$:
$\lfloor b'^{L}/n \rfloor \bmod b' = \lfloor b^{L}/n \rfloor \bmod b$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 2 (`integers-2025-A26-thm-2`). -/
theorem repetend_last_column_inv_eq (n L b : ℕ) (hL : 0 < L) (hbn : b < n)
    (hb : orderOf (b : ZMod n) = L) :
    (b ^ (L - 1) % n) ^ (L - 1 + 1) / n % (b ^ (L - 1) % n) = b ^ (L - 1 + 1) / n % b := by
  have hn : 0 < n := Nat.zero_lt_of_lt hbn
  let c := b ^ (L - 1) % n
  have hc : (c : ZMod n) = (b : ZMod n) ^ (L - 1) := by
    simp only [c, ZMod.natCast_mod, Nat.cast_pow]
  have hcb : (c : ZMod n) * b = 1 := by
    rw [hc, ← pow_succ, Nat.sub_add_cancel hL, ← hb, pow_orderOf_eq_one]
  have hcc : (c : ZMod n) ^ (L - 1) * c = 1 := by
    simpa only [mul_pow, one_pow, ← hc] using
      congrArg (fun z : ZMod n => z ^ (L - 1)) hcb
  have hback : c ^ (L - 1) % n = b := by
    have hpow : ((c ^ (L - 1) : ℕ) : ZMod n) = b := by
      rw [Nat.cast_pow]
      exact left_inv_eq_right_inv hcc hcb
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hbn] at hpow
  change c ^ (L - 1 + 1) / n % c = b ^ (L - 1 + 1) / n % b
  rw [repetend_column_digit_eq c _ _ hn, repetend_column_digit_eq b _ _ hn, hback]
  exact congrArg (· / n) (Nat.mul_comm c b)

-- The proof uses only `j * j' ≡ 1 [MOD L]`: it gives `Nat.Coprime j L` and, when `L = 0`, forces
-- `j = j' = 1`. The hypothesis `j ^ 2 ≢ 1` only makes the two columns distinct in the source.
set_option linter.unusedVariables false in
/-- **Columns $j$ and $j^{-1}$ of a repetend table match.** Let $n$ and $L \ge 1$ be natural
numbers, and consider the repetend table of $1/n$ whose rows are the natural numbers $1 \le b < n$
coprime to $n$ of multiplicative order $L$ modulo $n$, and whose column $j$ holds the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$. If $j$ and $j'$ are natural numbers with $j$ coprime to $L$,
$j^2 \not\equiv 1 \pmod L$ and $jj' \equiv 1 \pmod L$, then columns $j$ and $j'$ are equal as
multisets.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Theorem 2 (`integers-2025-A26-thm-2`). -/
theorem repetend_column_eq_column_of_mul_modEq_one (n L j j' : ℕ) (hL : 0 < L)
    (hj : Nat.Coprime j L) (hjsq : ¬ j ^ 2 ≡ 1 [MOD L]) (hjj : j * j' ≡ 1 [MOD L]) :
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = L
    (B.val.map fun b => b ^ (j + 1) / n % b) = B.val.map fun b => b ^ (j' + 1) / n % b := by
  intro B
  have hjj' : j' * j ≡ 1 [MOD L] := by rwa [Nat.mul_comm]
  -- `b ↦ b^j mod n` permutes the rows, with inverse `c ↦ c^(j') mod n`.
  have hinj : Set.InjOn (fun b => b ^ j % n) B := fun b hb b' hb' h => by
    rw [← (repetend_column_row_pow_mod hjj hb).2, ← (repetend_column_row_pow_mod hjj hb').2]
    exact congrArg (· ^ j' % n) h
  have himage : B.image (fun b => b ^ j % n) = B := by
    refine Finset.Subset.antisymm (fun c hc => ?_) (fun c hc => ?_)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
      exact (repetend_column_row_pow_mod hjj hb).1
    · exact Finset.mem_image.mpr ⟨_, (repetend_column_row_pow_mod hjj' hc).1,
        (repetend_column_row_pow_mod hjj' hc).2⟩
  conv_rhs => rw [← himage, Finset.image_val_of_injOn hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun b hb => ?_
  replace hb : b ∈ B := Finset.mem_val.mp hb
  -- The digit of `b^j mod n` in column `j'` is the digit of `b` in column `j`.
  have hn : 0 < n := by
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1).2
    omega
  simp only [Function.comp_apply]
  rw [repetend_column_digit_eq _ _ _ hn, repetend_column_digit_eq _ _ _ hn,
    (repetend_column_row_pow_mod hjj hb).2, Nat.mul_comm]

/-- **Repetend digits are symmetric under inverse indices.** Let $n, b, x, j, j'$ be natural
numbers and $L \ge 1$, and suppose $b$ has multiplicative order $L$ modulo $n$. For $y, c \ge 0$
put $b_y = b^y \bmod n$ and $r_{y,c} = \lfloor b_y^{c+1}/n \rfloor \bmod b_y$, the $c$-th digit
of $1/n$ in base $b_y$ when $n > 0$ and $b_y \ge 2$. If $\gcd(j, L) = 1$ and
$j j' \equiv 1 \pmod L$, then $r_{xj, j'} = r_{x, j}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 6 (`integers-2025-A26-lem-6`). -/
theorem repetend_digit_pow_mul_eq_of_mul_modEq_one (n b L x j j' : ℕ) (hL : 0 < L)
    (hb : orderOf (b : ZMod n) = L) (hj : Nat.Coprime j L) (hjj : j * j' ≡ 1 [MOD L]) :
    (b ^ (x * j) % n) ^ (j' + 1) / n % (b ^ (x * j) % n) = (b ^ x % n) ^ (j + 1) / n % (b ^ x % n)
    := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let c := b ^ x % n
  let d := b ^ (x * j) % n
  change d ^ (j' + 1) / n % d = c ^ (j + 1) / n % c
  have hc : c ^ j % n = d := by
    dsimp only [c, d]
    rw [pow_mul, Nat.pow_mod (b ^ x)]
  have hpow : (b : ZMod n) ^ (x * j * j') = (b : ZMod n) ^ x := by
    by_cases hj0 : j = 0
    · have hL1 : L = 1 := by simpa [hj0] using hj
      have hb1 := orderOf_eq_one_iff.mp (hb.trans hL1)
      simp [hb1]
    · have hfinite : IsOfFinOrder (b : ZMod n) := orderOf_pos_iff.mp (hb.symm ▸ hL)
      apply hfinite.pow_eq_pow_iff_modEq.mpr
      rw [hb]
      simpa only [Nat.mul_assoc, Nat.mul_one] using hjj.mul_left x
  have hd : d ^ j' % n = c := by
    dsimp only [c, d]
    rw [← Nat.pow_mod, ← pow_mul]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa only [Nat.cast_pow] using hpow
  rw [repetend_column_digit_eq _ _ _ hn, repetend_column_digit_eq _ _ _ hn, hc, hd, mul_comm d c]

end MetaMathlibExt
