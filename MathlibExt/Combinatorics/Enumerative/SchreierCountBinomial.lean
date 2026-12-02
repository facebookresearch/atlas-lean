/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SchreierCountPadovan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Binomial formula and recurrence for generalized Schreier counts

For positive `p` and `q`, erasing the maximum partitions the count by cardinality and gives a
binomial formula for every `n`, including `n = 0` where the sum is empty. Taking the `q`-th backward
difference with step `q` of the Padovan-like sequence gives the signed recurrence for
`n ≥ p + q + 1` after taking every `q`-th term.

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Linear Recurrences of Generalized Schreier Sets
  Revisited*, Journal of Integer Sequences 29 (2026), Article 26.2.2, pp. 1–18,
  Corollary 2, p. 5, and Equation (14), p. 10.
  <https://cs.uwaterloo.ca/journals/JIS/VOL29/Chu/chu27.pdf>

The formula uses the numerator $pi$ from Equation (14) and the proof of Corollary 2,
not the misprinted $ni$ in Corollary 2's displayed sum. The recurrence uses
`MetaMathlibExt.schreierCount_eq_schreierPadovan` from `SchreierCountPadovan.lean`.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem ceil_le_iff {a q x : ℕ} (hq : 0 < q) :
    (a + q - 1) / q ≤ x ↔ a ≤ q * x := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, Nat.mul_comm x q]
  omega

private theorem bound_iff {p q n i : ℕ} (hq : 0 < q) :
    i ≤ (n + 1) * q / (p + q) ↔ (p * i + q - 1) / q + i ≤ n + 1 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < p + q), Nat.mul_add, Nat.mul_comm i p]
  by_cases hi : i ≤ n + 1
  · have h (c : ℕ) : c + i ≤ n + 1 ↔ c ≤ n + 1 - i := by omega
    rw [h, ceil_le_iff hq, Nat.mul_comm q (n + 1 - i), Nat.sub_mul]
    have := Nat.mul_le_mul_right q hi
    omega
  · have hlt := Nat.mul_lt_mul_of_pos_right (by omega : n + 1 < i) hq
    exact iff_of_false (fun h => hlt.not_ge ((Nat.le_add_left _ _).trans h))
      (fun h => hi ((Nat.le_add_left _ _).trans h))

private theorem count_eq_sum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (n : ℕ) :
    schreierCount p q n =
      ∑ i ∈ Icc 1 ((n + 1) * q / (p + q)), (n - (p * i + q - 1) / q).choose (i - 1) := by
  let s := (Icc 1 n).powerset.filter fun F => n ∈ F ∧ ∀ x ∈ F, p * F.card ≤ q * x
  let t := Icc 1 ((n + 1) * q / (p + q))
  let L (i : ℕ) := (p * i + q - 1) / q
  have lower {i x : ℕ} : L i ≤ x ↔ p * i ≤ q * x := ceil_le_iff hq
  have erased (F : Finset ℕ) (hF : F ∈ s) :
      F.erase n ⊆ Ico (L F.card) n := by
    obtain ⟨hsub, _, hSch⟩ := mem_filter.mp hF
    intro x hx
    obtain ⟨hne, hxF⟩ := mem_erase.mp hx
    have hxb := (mem_Icc.mp ((mem_powerset.mp hsub) hxF)).2
    exact mem_Ico.mpr ⟨lower.mpr (hSch x hxF), lt_of_le_of_ne hxb hne⟩
  have maps : Set.MapsTo Finset.card (s : Set (Finset ℕ)) t := by
    intro F hF
    have hnF := (mem_filter.mp hF).2.1
    have hpos := card_pos.mpr ⟨n, hnF⟩
    have hcard := card_le_card (erased F hF)
    rw [card_erase_of_mem hnF, Nat.card_Ico] at hcard
    have hnL := lower.mpr ((mem_filter.mp hF).2.2 n hnF)
    refine mem_Icc.mpr ⟨hpos, (bound_iff hq).mpr ?_⟩
    change L F.card + F.card ≤ n + 1
    omega
  change s.card = _
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro i hi
  have hi₁ := (mem_Icc.mp hi).1
  have hLi : 1 ≤ L i := by
    by_contra! h
    have hh := lower.mp (show L i ≤ 0 by omega)
    have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < i)
    simp at hh
    omega
  have hLn : L i ≤ n := by
    have hb : L i + i ≤ n + 1 := (bound_iff hq).mp (mem_Icc.mp hi).2
    omega
  rw [← Nat.card_Ico, ← card_powersetCard]
  apply card_nbij' (fun F => F.erase n) (insert n)
  · intro F hF
    obtain ⟨hs, hc⟩ := mem_filter.mp hF
    change F.erase n ∈ (Ico (L i) n).powersetCard (i - 1)
    rw [mem_powersetCard, ← hc]
    exact ⟨erased F hs, card_erase_of_mem (mem_filter.mp hs).2.1⟩
  · intro G hG
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hG
    have hnG : n ∉ G := fun hnG => (mem_Ico.mp (hsub hnG)).2.false
    have hc : (insert n G).card = i := by rw [card_insert_of_notMem hnG, hcard]; omega
    have hb (x : ℕ) (hx : x ∈ insert n G) : L i ≤ x ∧ x ≤ n := by
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨hLn, le_rfl⟩
      · exact ⟨(mem_Ico.mp (hsub hx)).1, (mem_Ico.mp (hsub hx)).2.le⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr fun x hx =>
      mem_Icc.mpr ⟨hLi.trans (hb x hx).1, (hb x hx).2⟩, mem_insert_self _ _,
      fun x hx => hc ▸ lower.mp (hb x hx).1⟩, hc⟩
  · intro F hF
    exact insert_erase (mem_filter.mp (mem_filter.mp hF).1).2.1
  · intro G hG
    exact erase_insert (fun hnG => (mem_Ico.mp ((mem_powersetCard.mp hG).1 hnG)).2.false)

-- The binomial expansion of the backward difference of order k, with step q.
private def difference (q : ℕ) (a : ℕ → ℤ) (k t : ℕ) : ℤ :=
  ∑ i ∈ range (k + 1), (-1) ^ i * (k.choose i : ℤ) * a (t - i * q)

private theorem difference_succ (q : ℕ) (a : ℕ → ℤ) (k t : ℕ) :
    difference q a (k + 1) t = difference q a k t - difference q a k (t - q) := by
  let f (i : ℕ) := (-1 : ℤ) ^ i * a (t - i * q)
  have hshift (i : ℕ) : t - q - i * q = t - (i + 1) * q := by rw [Nat.add_mul, one_mul]; omega
  have hdiff : difference q a k (t - q) =
      -(∑ i ∈ range (k + 1), (k.choose i : ℤ) * f (i + 1)) := by
    rw [difference, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [hshift]
    simp only [f, pow_succ]
    ring
  have hexpand (j : ℕ) : difference q a j t =
      ∑ i ∈ range (j + 1), (j.choose i : ℤ) * f i := by
    unfold difference
    apply sum_congr rfl
    intro i _
    dsimp only [f]
    ring
  have htail : (∑ i ∈ range (k + 1), (k.choose (i + 1) : ℤ) * f (i + 1)) + f 0 =
      ∑ i ∈ range (k + 1), (k.choose i : ℤ) * f i := by
    calc
      _ = ∑ i ∈ range (k + 2), (k.choose i : ℤ) * f i := by
        rw [sum_range_succ' (fun i => (k.choose i : ℤ) * f i) (k + 1)]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
      _ = _ := by rw [sum_range_succ]; simp
  rw [hexpand, hexpand, hdiff, sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.cast_add, Nat.cast_one,
    one_mul, add_mul, sum_add_distrib, Nat.succ_eq_add_one]
  rw [add_assoc, htail]
  ring

private theorem difference_eq_padovan {p q : ℕ} (hq : 0 < q) (k t : ℕ)
    (ht : k * (p + q) ≤ t) :
    difference q (fun j => (schreierPadovan p q j : ℤ)) k t =
      schreierPadovan p q (t - k * (p + q)) := by
  induction k generalizing t with
  | zero => simp [difference]
  | succ k ih =>
    rw [Nat.succ_mul] at ht
    rw [difference_succ, ih t (by omega), ih (t - q) (by omega),
      schreierPadovan_rec hq (by omega : p + q ≤ t - k * (p + q)), Nat.cast_add]
    rw [show t - q - k * (p + q) = t - k * (p + q) - q by omega,
      show t - k * (p + q) - p - q = t - (k + 1) * (p + q) by rw [Nat.add_mul, one_mul]; omega]
    ring

/-- **Closed formula and recurrence for Schreier counts.** Let $p$ and $q$ be positive integers,
and write $|S^{p/q}_n|$ for the number of $(p, q)$-Schreier sets with maximum $n$. For every
natural number $n$,

$$|S^{p/q}_n| = \sum_{i=1}^{\lfloor (n+1)q/(p+q) \rfloor} \binom{n - \lceil pi/q \rceil}{i - 1},$$

and for every $n \ge p + q + 1$,

$$|S^{p/q}_n| = \sum_{i=1}^{q} (-1)^{i+1} \binom{q}{i} |S^{p/q}_{n-i}| + |S^{p/q}_{n-(p+q)}|.$$

The printed initial-term formula has $\lceil ni/q \rceil$ in place of $\lceil pi/q \rceil$, which is
false (for $p = 1$, $q = 2$, $n = 2$ one has $|S^{1/2}_2| = 2$ but the printed sum is $1$);
$\lceil pi/q \rceil$ is the paper's own formula (Section 3, equation for $|S^{p/q}_n|$). The
corollary states the formula for $1 \le n \le p + q$; it holds for every $n$, so the range
restriction is dropped.

Source: Hùng Việt Chu and Zachary Louis Vasseur, *Linear Recurrences of Generalized Schreier
Sets Revisited*, Journal of Integer Sequences 29 (2026), Article 26.2.2, Corollary 2
(`jis-2026-26.2.2-cor-2`). -/
public theorem schreierCount_formula_and_recurrence {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (∀ n, schreierCount p q n =
      ∑ i ∈ Finset.Icc 1 ((n + 1) * q / (p + q)), (n - (p * i + q - 1) / q).choose (i - 1)) ∧
    ∀ n, p + q + 1 ≤ n →
      (schreierCount p q n : ℤ) =
        ∑ i ∈ Finset.Icc 1 q, (-1) ^ (i + 1) * (q.choose i : ℤ) * schreierCount p q (n - i) +
          schreierCount p q (n - (p + q)) := by
  refine ⟨count_eq_sum hp hq, ?_⟩
  intro n hn
  let t := (n - 1) * q
  have hqle : q * (p + q) ≤ t := by
    dsimp only [t]
    rw [Nat.mul_comm q (p + q)]
    exact Nat.mul_le_mul_right q (by omega)
  have hd := difference_eq_padovan (p := p) hq q t hqle
  have hIndex (i : ℕ) (hi : i + 1 ≤ n) : t - i * q = (n - i - 1) * q := by
    dsimp only [t]
    rw [← Nat.sub_mul]
    congr 1
    omega
  have hc (i : ℕ) (hi : i + 1 ≤ n) :
      schreierPadovan p q (t - i * q) = schreierCount p q (n - i) := by
    rw [hIndex i hi, (schreierCount_eq_schreierPadovan hp hq (by omega : 1 ≤ n - i)).1]
  have hzero := hc 0 (by omega)
  simp only [zero_mul, Nat.sub_zero] at hzero
  rw [difference, show range (q + 1) = insert 0 (Icc 1 q) by ext i; simp; omega,
    sum_insert (by simp), pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_mul,
    Nat.sub_zero, hzero, Nat.mul_comm q (p + q), hc (p + q) hn] at hd
  have hsum : (∑ i ∈ Icc 1 q,
        (-1 : ℤ) ^ i * (q.choose i : ℤ) * schreierPadovan p q (t - i * q)) =
      -(∑ i ∈ Icc 1 q, (-1 : ℤ) ^ (i + 1) * (q.choose i : ℤ) * schreierCount p q (n - i)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [hc i (by have := (mem_Icc.mp hi).2; omega), pow_succ]
    ring
  rw [hsum, one_mul, ← sub_eq_add_neg] at hd
  exact (sub_eq_iff_eq_add.mp hd).trans (add_comm _ _)

end

end MetaMathlibExt
