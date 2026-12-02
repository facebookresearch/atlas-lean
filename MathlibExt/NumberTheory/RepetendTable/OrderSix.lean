/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.RepetendTable.LastDigit

/-!
# Order-six residues and repetend columns

An element of order six modulo a positive power of a prime congruent to one modulo six
differs from zero, one, minus one, two and the inverse of two.

For the same prime `p`, `k ≥ 1` and `t ∈ {1, 2}`, columns zero and five of the order-six
repetend table of `1 / (t * p ^ k)` differ. Cauchy's theorem provides a unit of order three;
multiplying it by `-1` gives a row of order six, so the nonzero last digit distinguishes
column five from the all-zero first column.

## References

* R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
  INTEGERS 25 (2025), Article A26, Lemma 16 (p. 24), Lemma 25 (p. 36), and Lemma 37 (p. 40).
  https://math.colgate.edu/~integers/z26/z26.pdf
-/

public section

namespace MetaMathlibExt

/-- **Order-six elements modulo a power of a prime congruent to $1$ mod $6$.** Let $p$ be a prime
with $p \equiv 1 \pmod 6$, let $k \ge 1$ and put $n = p^k$. If $b \in \mathbb{Z}/n\mathbb{Z}$ has
multiplicative order $6$, then $b \ne 0$, $2b \ne 1$, $b \ne 1$, $b \ne -1$ and $b \ne 2$ in
$\mathbb{Z}/n\mathbb{Z}$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 16 (`integers-2025-A26-lem-16`). -/
theorem orderOf_eq_six_ne_small_residues (p k : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (b : ZMod (p ^ k))
    (hb : orderOf b = 6) :
    b ≠ 0 ∧ 2 * b ≠ 1 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 := by
  have : Fact (1 < p ^ k) := ⟨one_lt_pow₀ hp.one_lt hk.ne'⟩
  obtain ⟨hb6, hmin⟩ := (orderOf_eq_iff (by decide : 0 < 6)).mp hb
  have hb3 := hmin 3 (by decide) (by decide)
  -- Since 9 is a unit, we can cancel it from 2 ^ 6 - 1 = 9 * (2 ^ 3 - 1).
  have h9 : IsUnit (9 : ZMod (p ^ k)) :=
    (ZMod.isUnit_iff_coprime 9 _).mpr (Nat.coprime_pow_primes 2 k (by decide : Nat.Prime 3) hp
      (by omega))
  have cube_of_six (h : (2 : ZMod (p ^ k)) ^ 6 = 1) : (2 : ZMod (p ^ k)) ^ 3 = 1 := by
    apply h9.mul_left_cancel
    linear_combination h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    simp at hb
  · intro h
    have hpow (m : ℕ) : (2 : ZMod (p ^ k)) ^ m * b ^ m = 1 := by
      rw [← mul_pow, h, one_pow]
    have h2 := cube_of_six (by simpa [hb6] using hpow 6)
    exact hb3 (by simpa [h2] using hpow 3)
  · rintro rfl
    simp at hb
  · rintro rfl
    exact hmin 2 (by decide) (by decide) (by simp)
  · rintro rfl
    exact hb3 (cube_of_six hb6)

/-- **Columns $0$ and $5$ of the order-$6$ repetend table of $t p^k$ differ.** Let $p$ be a prime
with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put $n = t p^k$. Let the rows be
the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$, and
let column $j$ be the multiset of the digits $\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows.
Then columns $0$ and $5$ are different.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 37 (`integers-2025-A26-lem-37`). -/
theorem repetend_column_zero_ne_five (p k t : ℕ) (hp : p.Prime) (hp6 : p % 6 = 1)
    (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    (B.val.map fun b => b ^ (0 + 1) / n % b) ≠ B.val.map fun b => b ^ (5 + 1) / n % b := by
  intro n B hmatch
  have hpq : p ≤ p ^ k := by
    simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ k from hk))
  have hn : 2 < n := by
    have hq : p ^ k ≤ n := Nat.le_mul_of_pos_left _ (by omega)
    have := hp.two_le
    omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hφ : 3 ∣ (p ^ k).totient := by
    rw [Nat.totient_prime_pow hp hk]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega : (p - 1) % 3 = 0)) _
  have hφn : 3 ∣ n.totient := by
    rcases ht with rfl | rfl
    · simpa [n] using hφ
    · have hcop : Nat.Coprime 2 (p ^ k) := by
        simpa using Nat.coprime_pow_primes 1 k (by decide : Nat.Prime 2) hp (by omega)
      simpa only [n, Nat.totient_mul hcop] using dvd_mul_of_dvd_right hφ (Nat.totient 2)
  rw [← ZMod.card_units_eq_totient n] at hφn
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod n)ˣ) 3 hφn
  have hneg : orderOf (-1 : (ZMod n)ˣ) = 2 := by
    rw [Units.orderOf_neg_one, ZMod.ringChar_zmod_n, ite_eq_right (by omega)]
  have hcomm : Commute u (-1 : (ZMod n)ˣ) := mul_comm _ _
  let v := u * (-1 : (ZMod n)ˣ)
  have hv : orderOf v = 6 := by
    have hc : Nat.Coprime (orderOf u) (orderOf (-1 : (ZMod n)ˣ)) := by
      rw [hu, hneg]
      decide
    simpa only [hu, hneg] using hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hc
  let b := (v : ZMod n).val
  have hbn : b < n := ZMod.val_lt _
  have hcop : Nat.Coprime b n := ZMod.val_coe_unit_coprime v
  have hbo : orderOf (b : ZMod n) = 6 := by
    rw [ZMod.natCast_zmod_val, orderOf_units, hv]
  have hb : 2 ≤ b := by
    by_contra! h
    have : b = 0 ∨ b = 1 := by omega
    rcases this with h | h <;> simp [h] at hbo
  have hbB : b ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hbn⟩, hcop, hbo⟩
  have hlast : b ^ (5 + 1) / n % b ≠ 0 := by
    simpa only [hbo] using repetend_last_digit_ne_zero n b (by omega) hb hcop
  have hmem : b ^ (5 + 1) / n % b ∈ B.val.map (fun a => a ^ (5 + 1) / n % a) :=
    Multiset.mem_map.mpr ⟨b, hbB, rfl⟩
  rw [← hmatch] at hmem
  obtain ⟨a, ha, hval⟩ := Multiset.mem_map.mp hmem
  have ha' : a < n := (Finset.mem_Ico.mp (Finset.mem_filter.mp (show a ∈ B from ha)).1).2
  exact hlast (by simpa [Nat.div_eq_of_lt ha'] using hval.symm)

end MetaMathlibExt
