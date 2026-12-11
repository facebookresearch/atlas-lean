/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
import MathlibExt.NumberTheory.RepetendTable.OrderSix
import MathlibExt.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix

/-!
# Columns one to three differ from columns zero and five

For `n = t * p ^ k`, where `p` is prime with `p % 6 = 1`, `0 < k` and `t = 1 ∨ t = 2`,
`MetaMathlibExt.repetend_columns_one_to_three_ne_zero_five` separates columns one, two and
three from columns zero and five in the order-six repetend table. Cyclicity of the unit group
gives exactly two rows, and their digit differences distinguish the columns.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26, Lemma 38.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Columns $1$, $2$, $3$ of the order-$6$ repetend table differ from columns $0$ and $5$.** Let
$p \equiv 1 \pmod 6$ be prime, $k \ge 1$, $t \in \{1, 2\}$ and $n = t p^k$, and let $B$ be the set
of integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and multiplicative order $6$ modulo $n$. For
$c \ge 0$ let column $c$ be the multiset of the digits $\lfloor b^{c+1}/n \rfloor \bmod b$ over
$b \in B$. Then for every $i \in \{1, 2, 3\}$ and $j \in \{0, 5\}$, columns $i$ and $j$ are
different multisets.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 38 (`integers-2025-A26-lem-38`). -/
public theorem repetend_columns_one_to_three_ne_zero_five (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ i ∈ ({1, 2, 3} : Finset ℕ), ∀ j ∈ ({0, 5} : Finset ℕ),
      (B.val.map fun b => b ^ (i + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b
    := by
  classical
  intro n B
  have hp2 : p ≠ 2 := by omega
  have hn : 1 < n := by
    have hq := Nat.one_lt_pow hk.ne' hp.one_lt
    have htpos : 0 < t := by omega
    exact lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ htpos)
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
  have hb' : b' ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩,
      hb'C, hb'O⟩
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
  let H : ℤ := if t = 1 then 0 else if b < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
  let D : ℕ → ℤ := fun i => ((b' ^ (i + 1) / n % b' : ℕ) : ℤ) - (b ^ (i + 1) / n % b : ℕ)
  obtain ⟨hD0, hD5, _, hD2, hD1, hD3, _⟩ :=
    repetend_digit_diffs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change D 0 = 0 at hD0
  change D 5 = 0 at hD5
  change D 2 = 1 - 2 * (b : ℤ) + n - H at hD2
  change (n : ℤ) * D 1 = (n - H) * D 2 at hD1
  change D 3 = D 2 at hD3
  obtain ⟨u, _, _, _, hb'val, _⟩ :=
    pow_mod_eqs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change (b' : ℤ) = n - b + 1 - H at hb'val
  have hD2ne : D 2 ≠ 0 := by
    intro hzero
    have heq : (b : ℤ) = b' := by omega
    exact hne (Int.ofNat_inj.mp heq)
  have hnH : (n : ℤ) - H ≠ 0 := by
    have hq : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos hp.pos k
    rcases ht with h | h
    · simpa [n, H, h] using hq.ne'
    · have ht1 : (2 : ℕ) ≠ 1 := by decide
      simp only [n, H, h, ht1, ite_false, Nat.cast_mul, Nat.cast_ofNat]
      split_ifs <;> omega
  have hD1ne : D 1 ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hD1
    exact (mul_ne_zero hnH hD2ne) hD1.symm
  intro i hi j hj hmatch
  have hiD : D i ≠ 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hD1ne
    · exact hD2ne
    · simpa only [hD3] using hD2ne
  have hjD : D j = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hD0
    · exact hD5
  have hdiff := (repetend_digit_diff_of_columns_eq n 6 b b' i j hcard hb hb' hne hmatch).1
  change D i = D j ∨ D i = -D j at hdiff
  apply hiD
  rcases hdiff with h | h <;> simpa only [hjD, neg_zero] using h

end

end MetaMathlibExt
