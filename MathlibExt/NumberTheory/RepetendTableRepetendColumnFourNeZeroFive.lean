/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.RepetendTable.DigitDifference
import MathlibExt.NumberTheory.RepetendTable.TwoRowColumns
import MathlibExt.NumberTheory.RepetendTable.OrderSix
import MathlibExt.NumberTheory.RepetendTableRepetendDigitDiffsOfOrderOfEqSix

/-!
# The fourth column of an order-six repetend table

For a prime `p` with `p % 6 = 1`, positive `k`, and `t = 1 ∨ t = 2`, column four
of the order-six repetend table modulo `t * p ^ k` differs from columns zero and five.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*,
INTEGERS 25 (2025), Article A26, Lemma 39.
-/

namespace MetaMathlibExt

@[expose] public section

private theorem card_rows (n : ℕ) [NeZero n] [Fact (1 < n)]
    [IsCyclic (ZMod n)ˣ]
    (hnonempty : ((Finset.Ico 1 n).filter fun b =>
      Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).Nonempty) :
    ((Finset.Ico 1 n).filter fun b =>
      Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6).card = 2 := by
  classical
  let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
  let U := Finset.univ.filter fun u : (ZMod n)ˣ => orderOf u = 6
  obtain ⟨b, hb⟩ := hnonempty
  have hcop := (Finset.mem_filter.mp hb).2.1
  have hord := (Finset.mem_filter.mp hb).2.2
  have hu : orderOf (ZMod.unitOfCoprime b hcop) = 6 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime, hord]
  have hcount : U.card = 2 := by
    have hd : 6 ∣ Fintype.card (ZMod n)ˣ := hu ▸ orderOf_dvd_card
    have ht : Nat.totient 6 = 2 := by decide
    simpa only [U, ht] using IsCyclic.card_orderOf_eq_totient (α := (ZMod n)ˣ) hd
  have hbij : U.card = B.card := by
    apply Finset.card_bij (s := U) (t := B) (fun (u : (ZMod n)ˣ) _ => (u : ZMod n).val)
    · intro u hu
      have ho := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt _⟩,
        ZMod.val_coe_unit_coprime u, ?_⟩
      · have hv : (u : ZMod n).val ≠ 0 := by
          intro hz
          exact u.ne_zero (by rw [← ZMod.natCast_zmod_val (u : ZMod n), hz, Nat.cast_zero])
        omega
      · rw [ZMod.natCast_zmod_val, orderOf_units, ho]
    · intro u hu v hv h
      apply Units.ext
      simpa only [ZMod.natCast_zmod_val] using congrArg (fun a : ℕ => (a : ZMod n)) h
    · intro a ha
      obtain ⟨haI, haC, haO⟩ := Finset.mem_filter.mp ha
      refine ⟨ZMod.unitOfCoprime a haC, ?_, ?_⟩
      · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← orderOf_units, ZMod.coe_unitOfCoprime, haO]
      · rw [ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt (Finset.mem_Ico.mp haI).2]
  exact hbij.symm.trans hcount

/-- **Column $4$ of the order-$6$ repetend table of $t p^k$ differs from columns $0$ and $5$.**
Let $p$ be a prime with $p \equiv 1 \pmod 6$, let $k \ge 1$ and $t \in \{1, 2\}$, and put
$n = t p^k$. Let the rows be the integers $b$ with $1 \le b < n$, $\gcd(b, n) = 1$ and
multiplicative order $6$ modulo $n$, and let column $j$ be the multiset of the digits
$\lfloor b^{j+1}/n \rfloor \bmod b$ over these rows. Then column $4$ is different from column $0$
and from column $5$.

Source: R. J. Booth and D. J. Horton, *Matched Column Sets in Repetend Tables*, INTEGERS 25 (2025),
Article A26, Lemma 39 (`integers-2025-A26-lem-39`). -/
public theorem repetend_column_four_ne_zero_five (p k t : ℕ) (hp : p.Prime)
    (hp6 : p % 6 = 1) (hk : 0 < k) (ht : t = 1 ∨ t = 2) :
    let n := t * p ^ k
    let B := (Finset.Ico 1 n).filter fun b => Nat.Coprime b n ∧ orderOf (b : ZMod n) = 6
    ∀ j ∈ ({0, 5} : Finset ℕ),
      (B.val.map fun b => b ^ (4 + 1) / n % b) ≠ B.val.map fun b => b ^ (j + 1) / n % b
    := by
  classical
  intro n B j hj hmatch
  have hpgt : 6 < p := by have := hp.two_le; omega
  have hpq : p ≤ p ^ k := by
    simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ k from hk)
  have hn : 6 < n := by
    have hq : p ^ k ≤ n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  have hnonempty : B.Nonempty := by
    by_contra hempty
    have he : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    have hsep := repetend_column_zero_ne_five p k t hp hp6 hk ht
    change (B.val.map (fun b => b ^ (0 + 1) / n % b)) ≠
      B.val.map (fun b => b ^ (5 + 1) / n % b) at hsep
    exact hsep (by rw [he]; rfl)
  have hcyclic : IsCyclic (ZMod n)ˣ := by
    have hc := ZMod.isCyclic_units_of_prime_pow p hp (by omega) k
    rcases ht with h | h
    · change IsCyclic (ZMod (t * p ^ k))ˣ
      rw [h, one_mul]
      exact hc
    · change IsCyclic (ZMod (t * p ^ k))ˣ
      rw [h]
      exact (ZMod.isCyclic_units_two_mul_iff_of_odd (p ^ k)
          ((hp.odd_of_ne_two (by omega)).pow)).mpr hc
  let := hcyclic
  have hcard : B.card = 2 := card_rows n hnonempty
  obtain ⟨b, hb⟩ := hnonempty
  obtain ⟨hbI, hbC, hbO⟩ := Finset.mem_filter.mp hb
  have hbn : b < n := (Finset.mem_Ico.mp hbI).2
  have hb2 : 2 ≤ b := by
    by_contra! h
    have he : b = 0 ∨ b = 1 := by omega
    rcases he with he | he <;> simp [he] at hbO
  let b' := b ^ 5 % n
  have hb'cast : (b' : ZMod n) = (b : ZMod n) ^ 5 := by
    simp only [b', ZMod.natCast_mod, Nat.cast_pow]
  have hb'O : orderOf (b' : ZMod n) = 6 := by
    have hc : Nat.Coprime (orderOf (b : ZMod n)) 5 := by rw [hbO]; decide
    rw [hb'cast, hc.orderOf_pow, hbO]
  have hb'C : Nat.Coprime b' n := by
    apply (ZMod.isUnit_iff_coprime b' n).mp
    rw [hb'cast]
    exact ((ZMod.isUnit_iff_coprime b n).mpr hbC).pow 5
  have hb'n : b' < n := Nat.mod_lt _ (by omega)
  have hb'1 : 1 ≤ b' := by
    by_contra! h
    have he : b' = 0 := by omega
    simp [he] at hb'O
  have hb'B : b' ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb'1, hb'n⟩, hb'C, hb'O⟩
  have hne : b ≠ b' := by
    intro he
    have hpow : (b : ZMod n) ^ 5 = b := by rw [← hb'cast, ← he]
    have hfour : (b : ZMod n) ^ 4 = 1 :=
      ((ZMod.isUnit_iff_coprime b n).mpr hbC).mul_right_cancel
        (by simpa only [← pow_succ, one_mul] using hpow)
    have hd := orderOf_dvd_of_pow_eq_one hfour
    rw [hbO] at hd
    norm_num at hd
  let r (c i : ℕ) := c ^ (i + 1) / n % c
  let D (i : ℕ) : ℤ := (r b' i : ℤ) - r b i
  let H : ℤ := if t = 1 then 0 else if b < p ^ k then (p ^ k : ℕ) else -((p ^ k : ℕ) : ℤ)
  have hd : D 0 = 0 ∧ D 5 = 0 ∧ D 2 = n - b - (b ^ 2 % n : ℕ) ∧
      D 2 = 1 - 2 * b + n - H ∧ (n : ℤ) * D 1 = (n - H) * D 2 ∧
      D 3 = D 2 ∧ (n : ℤ) * D 4 = H * D 2 :=
    repetend_digit_diffs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  obtain ⟨_, _, _, hfour, hfive, _⟩ :=
    pow_mod_eqs_of_orderOf_eq_six p k t b hp hp6 hk ht hbn hbO
  change ((b ^ 4 % n : ℕ) : ℤ) = n - b at hfour
  change (b' : ℤ) = n - b + 1 - H at hfive
  have hD2 : D 2 ≠ 0 := by
    have he : D 2 = (b' : ℤ) - b := by linarith only [hd.2.2.2.1, hfive]
    rw [he]
    exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hj' : j = 0 ∨ j = 5 := by simpa using hj
  have hDj : D j = 0 := by
    rcases hj' with rfl | rfl
    · exact hd.1
    · exact hd.2.1
  have hD4 : D 4 = 0 := by
    have hm := (repetend_digit_diff_of_columns_eq n 6 b b' 4 j
      hcard hb hb'B hne hmatch).1
    change D 4 = D j ∨ D 4 = -D j at hm
    rw [hDj, neg_zero] at hm
    exact hm.elim id id
  rcases ht with ht | ht
  · have hH : H = 0 := by simp [H, ht]
    have hB : B = {b, b'} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hb'B))
        (by rw [hcard, Finset.card_pair hne])).symm
    have hC (i : ℕ) : B.val.map (fun c => r c i) = {r b i, r b' i} := by
      simp [hB, Finset.insert_val_of_notMem (Finset.notMem_singleton.mpr hne)]
    have hmem : r b 4 ∈ B.val.map (fun c => r c j) := by
      rw [← hmatch]
      exact Multiset.mem_map.mpr ⟨b, hb, rfl⟩
    rw [hC] at hmem
    have hrj : r b' j = r b j := by dsimp [D] at hDj; omega
    have heq : r b 4 = r b j := by simpa [hrj] using hmem
    have digit_diff (d e : ℕ) : (n : ℤ) * ((r b e : ℤ) - r b d) =
        (b : ℤ) * (b ^ e % n : ℕ) - (b ^ (e + 1) % n : ℕ) -
        (b : ℤ) * (b ^ d % n : ℕ) + (b ^ (d + 1) % n : ℕ) := by
      simpa only [r, Nat.one_mul, pow_one, Nat.mod_eq_of_lt hbn] using
        repetend_digit_sub_eq n b 1 1 d e (by omega) hbC
    have hsix : b ^ 6 % n = 1 := by
      have hz : (b : ZMod n) ^ 6 = 1 := hbO ▸ pow_orderOf_eq_one _
      have hv := congrArg ZMod.val hz
      simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] using hv
    have hzero : r b 0 = 0 := by simp [r, Nat.div_eq_of_lt hbn]
    rcases hj' with rfl | rfl
    · have hz : r b 4 = 0 := heq.trans hzero
      have hh := digit_diff 0 4
      norm_num only [pow_zero, Nat.reduceAdd, Nat.mod_eq_of_lt (by omega : 1 < n), pow_one,
        Nat.mod_eq_of_lt hbn, Nat.cast_one] at hh
      rw [hfour, hfive, hH, hz, hzero] at hh
      have hpos := mul_nonneg (show 0 ≤ (b : ℤ) - 2 by omega)
        (show 0 ≤ (n : ℤ) - b - 1 by omega)
      nlinarith only [hh, hpos, hn]
    · have hh := digit_diff 4 5
      norm_num only [Nat.reduceAdd] at hh
      rw [hsix, hfour, hfive, hH, heq] at hh
      norm_num only [sub_self, mul_zero, Nat.cast_one] at hh
      nlinarith only [hh, hn]
  · have hH : H ≠ 0 := by
      simp only [H, ht, Nat.reduceEqDiff, ite_false]
      split_ifs <;> simpa only [ne_eq, neg_eq_zero, Nat.cast_eq_zero] using
        (pow_ne_zero k hp.ne_zero)
    exact (mul_ne_zero hH hD2) (by simpa only [hD4, mul_zero] using hd.2.2.2.2.2.2.symm)

end

end MetaMathlibExt
