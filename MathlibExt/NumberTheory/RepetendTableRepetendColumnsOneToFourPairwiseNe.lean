/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.RepetendTable.LastDigit
import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
import MathlibExt.NumberTheory.RepetendTable.OrderSix
import MathlibExt.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix
import MathlibExt.NumberTheory.RepetendTableRepetendColumnFourNeZeroFive

/-!
# Columns one to four of an order-six repetend table are pairwise different

For `n = t * p ^ k`, where `p` is prime with `p % 6 = 1`, `0 < k` and `t = 1 ∨ t = 2`,
`MetaMathlibExt.repetend_columns_one_to_four_pairwise_ne` shows that no two of the columns
one, two, three and four of the order-six repetend table are equal.

## Implementation notes

The table has exactly two rows, a base `b` of order six and `b ^ 5 % n`. Equal columns have
equal digit sums and digit differences equal up to sign
(`MetaMathlibExt.repetend_digit_diff_of_columns_eq`), and the digit differences of the two
rows are known (`MetaMathlibExt.repetend_digit_diffs_of_orderOf_eq_six`). This leaves three
pairs, which the digits of the row `b` settle: each digit satisfies
`n * r_j = b * b_j - b_(j+1)`, where `b_j = b ^ j % n` (`digit_mul_eq` below), and the powers
`b_j` are given by `MetaMathlibExt.pow_mod_eqs_of_orderOf_eq_six`. The digits then satisfy
`r_1 + r_4 = r_3 = r_2 + r_5`, and the last digit `r_5` is not zero.

## References

* [R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*
  (Lemma 40, p. 41)][booth2025matched]
-/

namespace MetaMathlibExt

@[expose] public section

/-- The repetend digit formula: for natural numbers `n`, `c` and `j`, the digit
`r = ⌊c ^ (j + 1) / n⌋ mod c` satisfies `n * r = c * (c ^ j mod n) - c ^ (j + 1) mod n`. -/
private theorem digit_mul_eq (n c j : ℕ) :
    (n : ℤ) * ((c ^ (j + 1) / n % c : ℕ) : ℤ) =
      (c : ℤ) * ((c ^ j % n : ℕ) : ℤ) - ((c ^ (j + 1) % n : ℕ) : ℤ) := by
  have hdigit : c ^ (j + 1) / n % c = c * (c ^ j % n) / n := by
    rw [← Nat.mod_mul_left_div_self, pow_succ', Nat.mul_mod_mul_left]
  have hrem : c * (c ^ j % n) % n = c ^ (j + 1) % n := by
    rw [Nat.mul_mod_mod, pow_succ']
  have h := Nat.div_add_mod (c * (c ^ j % n)) n
  rw [hrem, ← hdigit] at h
  have h' : (n : ℤ) * ((c ^ (j + 1) / n % c : ℕ) : ℤ) + ((c ^ (j + 1) % n : ℕ) : ℤ) =
      (c : ℤ) * ((c ^ j % n : ℕ) : ℤ) := by
    exact_mod_cast h
  linarith

/-- The digits of a row of an order-six repetend table of `t * p ^ k`: if
`n * X_j = b * c_j - c_(j+1)` for `j = 1, …, 5`, with the powers `c_j = b ^ j % n` of
`MetaMathlibExt.pow_mod_eqs_of_orderOf_eq_six`, then `X_1 = u`, `X_3 = b - 1`,
`X_4 = b - u - 1` and `X_2 + X_5 = X_3`. -/
private theorem row_digits {n b H u c1 c2 c3 c4 c5 c6 X1 X2 X3 X4 X5 : ℤ} (hn0 : n ≠ 0)
    (h1 : n * X1 = b * c1 - c2) (h2 : n * X2 = b * c2 - c3) (h3 : n * X3 = b * c3 - c4)
    (h4 : n * X4 = b * c4 - c5) (h5 : n * X5 = b * c5 - c6) (hc1 : c1 = b)
    (hc2 : c2 = b - 1 + H) (hc3 : c3 = n - 1) (hc4 : c4 = n - b) (hc5 : c5 = n - b + 1 - H)
    (hc6 : c6 = 1) (hsq : b ^ 2 = u * n + b - 1 + H) :
    X1 = u ∧ X3 = b - 1 ∧ X4 = b - u - 1 ∧ X2 + X5 = X3 := by
  have e1 : n * (X1 - u) = 0 := by linear_combination h1 + b * hc1 - hc2 + hsq
  have e3 : n * (X3 - (b - 1)) = 0 := by linear_combination h3 + b * hc3 - hc4
  have e4 : n * (X4 - (b - u - 1)) = 0 := by linear_combination h4 + b * hc4 - hc5 - hsq
  have e25 : n * (X2 + X5 - X3) = 0 := by
    linear_combination h2 + h5 - h3 + b * hc2 + b * hc5 - b * hc3 - hc3 - hc6 + hc4
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left hn0)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_left hn0)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e4).resolve_left hn0)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp e25).resolve_left hn0)

/-- The arithmetic of the pairs of columns: with the digits `X_j` of the row `b`, the digit
differences `D_j` of the two rows, and `H` and `n = t * q` as in
`MetaMathlibExt.pow_mod_eqs_of_orderOf_eq_six`, the conditions of
`MetaMathlibExt.repetend_digit_diff_of_columns_eq` fail for the pairs `1, 2`, `1, 3`, `1, 4`,
`2, 3` and `2, 4` of columns (with `D_3 = D_2`). `h45` and `h40` say that column `4` differs
from columns `5` and `0`. -/
private theorem pairs_absurd {n q H b u X1 X2 X3 X4 X5 D1 D2 D4 : ℤ} (hn0 : n ≠ 0) (hq0 : 0 < q)
    (hb2 : 2 ≤ b) (hH : (H = 0 ∧ n = q) ∨ (H = q ∧ n = 2 * q) ∨ (H = -q ∧ n = 2 * q))
    (hD1 : n * D1 = (n - H) * D2) (hD4 : n * D4 = H * D2) (hD2ne : D2 ≠ 0)
    (hsq : b ^ 2 = u * n + b - 1 + H) (hX1 : X1 = u) (hX3 : X3 = b - 1) (hX4 : X4 = b - u - 1)
    (hX25 : X2 + X5 = X3) (hX5 : X5 ≠ 0) (h45 : X4 = X5 → D4 = 0 → False)
    (h40 : X4 = 0 → D4 = 0 → False) :
    ((D1 = D2 ∨ D1 = -D2) → 2 * X1 + D1 = 2 * X2 + D2 → False) ∧
      ((D1 = D2 ∨ D1 = -D2) → 2 * X1 + D1 = 2 * X3 + D2 → False) ∧
      ((D1 = D4 ∨ D1 = -D4) → 2 * X1 + D1 = 2 * X4 + D4 → False) ∧
      (2 * X2 + D2 = 2 * X3 + D2 → False) ∧ ((D2 = D4 ∨ D2 = -D4) → False) := by
  have hX14 : X1 + X4 = X3 := by rw [hX1, hX4, hX3]; ring
  rcases hH with ⟨hH0, -⟩ | ⟨hH0, hn2⟩ | ⟨hH0, hn2⟩
  · -- `t = 1`: then `D1 = D2` and `D4 = 0`.
    rw [hH0, sub_zero] at hD1
    rw [hH0, zero_mul] at hD4
    have e1 : D1 = D2 := mul_left_cancel₀ hn0 hD1
    have e4 : D4 = 0 := (mul_eq_zero.mp hD4).resolve_left hn0
    refine ⟨fun _ hs => h45 (by linarith) e4, fun _ hs => h40 (by linarith) e4, ?_,
      fun hs => hX5 (by linarith), ?_⟩
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) <;> exact hD2ne (by linarith)
  · -- `t = 2` and `H = q`: then `2 * D1 = D2` and `2 * D4 = D2`.
    rw [hH0, hn2] at hD1 hD4 hsq
    have e1 : 2 * D1 - D2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hD1 : q * (2 * D1 - D2) = 0)).resolve_left hq0.ne'
    have e4 : 2 * D4 - D2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hD4 : q * (2 * D4 - D2) = 0)).resolve_left hq0.ne'
    refine ⟨?_, ?_, ?_, fun hs => hX5 (by linarith), ?_⟩
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) hs
      · -- The digits `X1` and `X4` agree, so `b * (b - q - 1) = -1`.
        have hu : u = b - u - 1 := by linarith
        have hb1 : b * (b - q - 1) = -1 := by linear_combination hsq + q * hu
        rcases le_or_gt 0 (b - q - 1) with hs0 | hs0
        · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ b) hs0]
        · have hs1 : b - q - 1 + 1 ≤ 0 := by linarith
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℤ) ≤ b) hs1]
      · exact hD2ne (by linarith)
    · rintro (h | h) <;> exact hD2ne (by linarith)
  · -- `t = 2` and `H = -q`: then `2 * D1 = 3 * D2` and `2 * D4 = -D2`.
    rw [hH0, hn2] at hD1 hD4
    have e1 : 2 * D1 - 3 * D2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hD1 : q * (2 * D1 - 3 * D2) = 0)).resolve_left
        hq0.ne'
    have e4 : 2 * D4 + D2 = 0 :=
      (mul_eq_zero.mp (by linear_combination hD4 : q * (2 * D4 + D2) = 0)).resolve_left hq0.ne'
    refine ⟨?_, ?_, ?_, fun hs => hX5 (by linarith), ?_⟩
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) _ <;> exact hD2ne (by linarith)
    · rintro (h | h) <;> exact hD2ne (by linarith)

/-- **Columns $1$ to $4$ of the order-$6$ repetend table of $t p^k$ are pairwise different.** Let
$p$ be a prime with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put $n = t p^k$.
Let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$
modulo $n$, and let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$
over these rows. Then for all distinct $i, j \in \{1, 2, 3, 4\}$ columns $i$ and $j$ are
different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 40 (`integers-2025-A26-lem-40`). -/
public theorem repetend_columns_one_to_four_pairwise_ne (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i ∈ Finset.Icc 1 4, ∀ j ∈ Finset.Icc 1 4, i ≠ j →
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b := by
  classical
  intro n B
  have hp2 : p ≠ 2 := by omega
  have hq1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  have hn : 1 < n := by
    have htpos : 0 < t := by omega
    exact lt_of_lt_of_le hq1 (Nat.le_mul_of_pos_left _ htpos)
  let : NeZero n := ⟨by omega⟩
  let : Fact (1 < n) := ⟨hn⟩
  let : IsCyclic (ZMod n)ˣ := by
    have hc := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    rcases ht with h | h
    · change IsCyclic (ZMod (t * p ^ k))ˣ
      rw [h, one_mul]
      exact hc
    · have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
      change IsCyclic (ZMod (t * p ^ k))ˣ
      rw [h]
      exact (ZMod.isCyclic_units_two_mul_iff_of_odd (p ^ k) hodd).mpr hc
  -- The table has a row `b`.
  have hB : B.Nonempty := by
    by_contra h
    have hempty : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hne : (B.val.map fun b => b ^ (0 + 1) / n % b) ≠
        B.val.map fun b => b ^ (5 + 1) / n % b :=
      repetend_column_zero_ne_five p k t hp hp6 hk ht
    exact hne (by rw [hempty]; rfl)
  obtain ⟨b, hb⟩ := hB
  obtain ⟨hbI, hbC, hbO⟩ := Finset.mem_filter.mp hb
  have hbn := (Finset.mem_Ico.mp hbI).2
  have hb2 : 2 ≤ b := by
    by_contra! h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with h | h <;> simp [h] at hbO
  -- The other row is `b' = b ^ 5 % n`.
  let b' := b ^ 5 % n
  have hb'cast : (b' : ZMod n) = (b : ZMod n) ^ 5 := by
    simp only [b', ZMod.natCast_mod, Nat.cast_pow]
  have hb'O : orderOf (b' : ZMod n) = 6 := by
    have hcop : Nat.Coprime (orderOf (b : ZMod n)) 5 := by rw [hbO]; decide
    rw [hb'cast, hcop.orderOf_pow, hbO]
  have hb'C : Nat.Coprime b' n := by
    apply (ZMod.isUnit_iff_coprime b' n).mp
    rw [hb'cast]
    exact ((ZMod.isUnit_iff_coprime b n).mpr hbC).pow 5
  have hb'n : b' < n := Nat.mod_lt _ (by omega)
  have hb' : b' ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, hb'n⟩, hb'C, hb'O⟩
    have hb'0 : b' ≠ 0 := by
      intro h
      simp only [h, Nat.cast_zero, orderOf_zero] at hb'O
      omega
    omega
  have hne : b ≠ b' := by
    intro heq
    have hpow : (b : ZMod n) ^ 2 = 1 := by
      calc
        (b : ZMod n) ^ 2 = (b : ZMod n) ^ 5 * (b : ZMod n) := by
          rw [← hb'cast, ← heq, pow_two]
        _ = (b : ZMod n) ^ 6 := (pow_succ _ _).symm
        _ = 1 := hbO ▸ pow_orderOf_eq_one _
    exact (pow_ne_one_of_lt_orderOf (by decide) (by rw [hbO]; decide)) hpow
  -- These are the only rows.
  let f (c : {c // c ∈ B}) : (ZMod n)ˣ :=
    ZMod.unitOfCoprime c.val (Finset.mem_filter.mp c.property).2.1
  have hf (c : {c // c ∈ B}) : orderOf (f c) = 6 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact (Finset.mem_filter.mp c.property).2.2
  have hcardUnits : (Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 6).card = 2 := by
    have hdiv : 6 ∣ Fintype.card (ZMod n)ˣ := by
      rw [← hf ⟨b, hb⟩]
      exact orderOf_dvd_card
    have ht6 : Nat.totient 6 = 2 := by decide
    simpa only [ht6] using IsCyclic.card_orderOf_eq_totient (α := (ZMod n)ˣ) hdiv
  have hle : B.card ≤ 2 := by
    rw [← hcardUnits, ← Finset.card_attach]
    apply Finset.card_le_card_of_injOn f
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf c⟩
    · intro c _ d _ heq
      apply Subtype.ext
      have hv := congrArg (fun u : (ZMod n)ˣ => (u : ZMod n).val) heq
      simpa only [f, ZMod.coe_unitOfCoprime,
        ZMod.val_cast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp c.property).1).2,
        ZMod.val_cast_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp d.property).1).2] using hv
  have hcard : B.card = 2 := by
    have hge := Finset.card_le_card (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hb'))
    rw [Finset.card_pair hne] at hge
    omega
  have hBeq : B = {b, b'} :=
    (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hb'))
      (by rw [hcard, Finset.card_pair hne])).symm
  have hrow (c : ℕ) (hc : c ∈ B.val) : c = b ∨ c = b' := by
    rw [hBeq] at hc
    simpa using hc
  -- The digit differences `D j` of the two rows, and the digits `X j` of the row `b`.
  let H : ℤ := if t = 1 then 0 else if b < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
  let D : ℕ → ℤ := fun i => ((b' ^ (i + 1) / n % b' : ℕ) : ℤ) - (b ^ (i + 1) / n % b : ℕ)
  let X : ℕ → ℤ := fun i => ((b ^ (i + 1) / n % b : ℕ) : ℤ)
  obtain ⟨_, hD5, _, hD2, hD1, hD3, hD4⟩ :=
    repetend_digit_diffs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change D 5 = 0 at hD5
  change D 2 = 1 - 2 * (b : ℤ) + n - H at hD2
  change (n : ℤ) * D 1 = (n - H) * D 2 at hD1
  change D 3 = D 2 at hD3
  change (n : ℤ) * D 4 = H * D 2 at hD4
  obtain ⟨u, hc2, hc3, hc4, hc5, hsq, -, -⟩ :=
    pow_mod_eqs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change ((b ^ 2 % n : ℕ) : ℤ) = b - 1 + H at hc2
  change ((b ^ 3 % n : ℕ) : ℤ) = n - 1 at hc3
  change ((b ^ 4 % n : ℕ) : ℤ) = n - b at hc4
  change ((b ^ 5 % n : ℕ) : ℤ) = n - b + 1 - H at hc5
  have hc1 : ((b ^ 1 % n : ℕ) : ℤ) = b := by rw [pow_one, Nat.mod_eq_of_lt hbn]
  have hc6 : ((b ^ 6 % n : ℕ) : ℤ) = 1 := by
    have h6 : ((b ^ 6 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
      push_cast
      rw [← hbO]
      exact pow_orderOf_eq_one _
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp h6, Nat.mod_eq_of_lt hn, Nat.cast_one]
  have hc2' : ((b ^ (1 + 1) % n : ℕ) : ℤ) = b - 1 + H := hc2
  have hc3' : ((b ^ (2 + 1) % n : ℕ) : ℤ) = n - 1 := hc3
  have hc4' : ((b ^ (3 + 1) % n : ℕ) : ℤ) = n - b := hc4
  have hc5' : ((b ^ (4 + 1) % n : ℕ) : ℤ) = n - b + 1 - H := hc5
  have hc6' : ((b ^ (5 + 1) % n : ℕ) : ℤ) = 1 := hc6
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  -- The digits of the row `b`.
  obtain ⟨hX1, hX3, hX4, hX25⟩ := row_digits hn0 (digit_mul_eq n b 1) (digit_mul_eq n b 2)
    (digit_mul_eq n b 3) (digit_mul_eq n b 4) (digit_mul_eq n b 5) hc1 hc2' hc3' hc4' hc5' hc6'
    hsq
  have hX5 : X 5 ≠ 0 := by
    have hlast : b ^ (5 + 1) / n % b ≠ 0 := by
      simpa only [hbO] using repetend_last_digit_ne_zero n b (by omega) hb2 hbC
    change ((b ^ (5 + 1) / n % b : ℕ) : ℤ) ≠ 0
    exact_mod_cast hlast
  -- `D 2 ≠ 0`, since the rows differ.
  obtain ⟨-, -, -, -, hb'val, -⟩ := pow_mod_eqs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change (b' : ℤ) = n - b + 1 - H at hb'val
  have hD2ne : D 2 ≠ 0 := by
    intro hzero
    have heq : (b : ℤ) = b' := by omega
    exact hne (Int.ofNat_inj.mp heq)
  -- The three cases of `H`.
  have hq0 : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp.pos k
  have hH : (H = 0 ∧ (n : ℤ) = (p ^ k : ℕ)) ∨ (H = (p ^ k : ℕ) ∧ (n : ℤ) = 2 * (p ^ k : ℕ)) ∨
      (H = -((p ^ k : ℕ) : ℤ) ∧ (n : ℤ) = 2 * (p ^ k : ℕ)) := by
    rcases ht with h | h
    · left
      simp [H, n, h]
    · right
      have ht1 : (2 : ℕ) ≠ 1 := by decide
      by_cases hlt : b < p ^ k
      · left
        simp [H, n, h, ht1, hlt]
      · right
        simp [H, n, h, ht1, hlt]
  -- Column `4` differs from columns `5` and `0`.
  have h4 : ∀ j ∈ ({0, 5} : Finset ℕ), (B.val.map fun c => c ^ (4 + 1) / n % c) ≠
      B.val.map fun c => c ^ (j + 1) / n % c :=
    repetend_column_four_ne_zero_five p k t hp hp6 hk ht
  have h45 : X 4 = X 5 → D 4 = 0 → False := by
    intro hX45 hD40
    apply h4 5 (by simp)
    refine Multiset.map_congr rfl fun c hc => ?_
    rcases hrow c hc with h | h <;> rw [h]
    · have hx : ((b ^ (4 + 1) / n % b : ℕ) : ℤ) = ((b ^ (5 + 1) / n % b : ℕ) : ℤ) := hX45
      exact_mod_cast hx
    · have e4 : D 4 = ((b' ^ (4 + 1) / n % b' : ℕ) : ℤ) - X 4 := rfl
      have e5 : D 5 = ((b' ^ (5 + 1) / n % b' : ℕ) : ℤ) - X 5 := rfl
      have hy : ((b' ^ (4 + 1) / n % b' : ℕ) : ℤ) = ((b' ^ (5 + 1) / n % b' : ℕ) : ℤ) := by
        linarith
      exact_mod_cast hy
  have h40 : X 4 = 0 → D 4 = 0 → False := by
    intro hX40 hD40
    apply h4 0 (by simp)
    refine Multiset.map_congr rfl fun c hc => ?_
    rcases hrow c hc with h | h <;> rw [h]
    · rw [zero_add, pow_one, Nat.div_eq_of_lt hbn, Nat.zero_mod]
      have hx : ((b ^ (4 + 1) / n % b : ℕ) : ℤ) = 0 := hX40
      exact_mod_cast hx
    · rw [zero_add, pow_one, Nat.div_eq_of_lt hb'n, Nat.zero_mod]
      have e4 : D 4 = ((b' ^ (4 + 1) / n % b' : ℕ) : ℤ) - X 4 := rfl
      have hy : ((b' ^ (4 + 1) / n % b' : ℕ) : ℤ) = 0 := by linarith
      exact_mod_cast hy
  obtain ⟨h12, h13, h14, h23, h24⟩ := pairs_absurd hn0 hq0 (by exact_mod_cast hb2) hH hD1 hD4
    hD2ne hsq hX1 hX3 hX4 hX25 hX5 h45 h40
  -- The digit sum of a column is the sum of the digits of its two rows.
  have hsum (m : ℕ) : ((B.val.map fun c => c ^ (m + 1) / n % c).sum : ℤ) = 2 * X m + D m := by
    have h : (B.val.map fun c => c ^ (m + 1) / n % c).sum =
        b ^ (m + 1) / n % b + b' ^ (m + 1) / n % b' := by
      rw [← Finset.sum_eq_multiset_sum, hBeq, Finset.sum_pair hne]
    rw [h]
    change ((b ^ (m + 1) / n % b + b' ^ (m + 1) / n % b' : ℕ) : ℤ) =
      2 * ((b ^ (m + 1) / n % b : ℕ) : ℤ) +
        (((b' ^ (m + 1) / n % b' : ℕ) : ℤ) - ((b ^ (m + 1) / n % b : ℕ) : ℤ))
    push_cast
    ring
  -- The pairs with `i < j`.
  have hlt : ∀ i j, 1 ≤ i → i < j → j ≤ 4 →
      (B.val.map fun c => c ^ (i + 1) / n % c) ≠ B.val.map fun c => c ^ (j + 1) / n % c := by
    intro i j hi hij hj hmatch
    obtain ⟨hdiff, hs⟩ := repetend_digit_diff_of_columns_eq n 6 b b' i j hcard hb hb' hne hmatch
    change D i = D j ∨ D i = -D j at hdiff
    have hs' : 2 * X i + D i = 2 * X j + D j := by
      rw [← hsum i, ← hsum j]
      exact_mod_cast hs
    have hi3 : i ≤ 3 := by omega
    interval_cases i <;> interval_cases j
    · exact h12 hdiff hs'
    · rw [hD3] at hdiff hs'
      exact h13 hdiff hs'
    · exact h14 hdiff hs'
    · rw [hD3] at hs'
      exact h23 hs'
    · exact h24 hdiff
    · rw [hD3] at hdiff
      exact h24 hdiff
  intro i hi j hj hij
  obtain ⟨hi1, hi4⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj1, hj4⟩ := Finset.mem_Icc.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j hi1 h hj4
  · exact fun hmatch => hlt j i hj1 h hi4 hmatch.symm

end

end MetaMathlibExt
