/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedSchreierPadovan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SchreierCountPadovan

/-!
# Binomial formula and recurrence for generalized Schreier counts

For positive `p` and `q`, erasing the maximum partitions the count by cardinality and gives a
binomial formula for every `n`, including `n = 0` where the sum is empty. Iterating the forward
difference with step `q` on the Padovan-like sequence and reflecting its binomial expansion give
the signed recurrence for `n ≥ p + q + 1` after taking every `q`-th term.

## References

* Hùng Việt Chu and Zachary Louis Vasseur, *Linear Recurrences of Generalized Schreier Sets
  Revisited*, Journal of Integer Sequences 29 (2026), Article 26.2.2, pp. 1–18,
  Corollary 2, p. 5, and Equation (14), p. 10.
  <https://cs.uwaterloo.ca/journals/JIS/VOL29/Chu/chu27.pdf>

The formula uses the numerator $pi$ from Equation (14) and the proof of Corollary 2,
not the misprinted $ni$ in Corollary 2's displayed sum. The recurrence uses
`MetaMathlibExt.schreierCount_eq_schreierPadovan` from `SchreierCountPadovan.lean`.
The reflection of Mathlib's forward-difference expansion follows `recurrence` in
`MaximalSchreierCount.lean`.
-/

namespace MetaMathlibExt

@[expose] public section

open Finset

private theorem bound_iff {p q n i : ℕ} (hq : 0 < q) :
    i ≤ (n + 1) * q / (p + q) ↔ (p * i + q - 1) / q + i ≤ n + 1 := by
  rw [Nat.le_div_iff_mul_le (by omega : 0 < p + q), Nat.mul_add, Nat.mul_comm i p]
  by_cases hi : i ≤ n + 1
  · have h (c : ℕ) : c + i ≤ n + 1 ↔ c ≤ n + 1 - i := by omega
    rw [h, (Nat.le_mul_iff_le_right hq).symm, Nat.mul_comm q (n + 1 - i), Nat.sub_mul]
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
  have lower {i x : ℕ} : L i ≤ x ↔ p * i ≤ q * x := (Nat.le_mul_iff_le_right hq).symm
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

-- Each forward difference shifts the Padovan sequence back by p.
private theorem fwdDiff_iter_eq_schreierPadovan {p q : ℕ} (hq : 0 < q) (k y : ℕ)
    (hy : k * p ≤ y) :
    (fwdDiff q)^[k] (fun j => (schreierPadovan p q j : ℤ)) y =
      schreierPadovan p q (y - k * p) := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul] at hy
    rw [Function.iterate_succ_apply']
    change (fwdDiff q)^[k] (fun j => (schreierPadovan p q j : ℤ)) (y + q) -
      (fwdDiff q)^[k] (fun j => (schreierPadovan p q j : ℤ)) y = _
    rw [ih (y + q) (by omega), ih y (by omega),
      schreierPadovan_rec hq (by omega : p + q ≤ y + q - k * p), Nat.cast_add,
      show y + q - k * p - q = y - k * p by omega,
      show y + q - k * p - p - q = y - (k + 1) * p by rw [Nat.succ_mul]; omega,
      add_sub_cancel_left]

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
  let a (j : ℕ) : ℤ := schreierPadovan p q j
  let y := (n - 1 - q) * q
  have hy : q * p ≤ y := by
    rw [Nat.mul_comm q p]
    exact Nat.mul_le_mul_right q (by omega)
  have hpad : (fwdDiff q)^[q] a y = schreierCount p q (n - (p + q)) := by
    rw [fwdDiff_iter_eq_schreierPadovan hq q y hy]
    have hindex : y - q * p = (n - (p + q) - 1) * q := by
      dsimp only [y]
      rw [Nat.mul_comm q p, ← Nat.sub_mul]
      congr 1
      omega
    rw [hindex, (schreierCount_eq_schreierPadovan hp hq (by omega : 1 ≤ n - (p + q))).1]
  -- Reflect the forward-difference sum to index terms by distance from n.
  have h := fwdDiff_iter_eq_sum_shift q a q y
  rw [← sum_range_reflect] at h
  have hsum : (fwdDiff q)^[q] a y =
      ∑ i ∈ range (q + 1), (-1 : ℤ) ^ i * (q.choose i : ℤ) * schreierCount p q (n - i) := by
    refine h.trans (sum_congr rfl fun i hi => ?_)
    have hiq : i ≤ q := by simpa using hi
    have hindex : y + (q - i) * q = (n - i - 1) * q := by
      dsimp only [y]
      rw [← Nat.add_mul]
      congr 1
      omega
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, zsmul_eq_mul, Nat.cast_id, Int.cast_id, a]
    rw [Nat.choose_symm hiq, show q - (q - i) = i by omega, hindex,
      (schreierCount_eq_schreierPadovan hp hq (by omega : 1 ≤ n - i)).1]
  have hsplit : range (q + 1) = insert 0 (Icc 1 q) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hpad, hsplit, sum_insert (by simp)] at hsum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hsum
  have hsign : (∑ i ∈ Icc 1 q,
        (-1 : ℤ) ^ i * (q.choose i : ℤ) * schreierCount p q (n - i)) =
      -(∑ i ∈ Icc 1 q, (-1 : ℤ) ^ (i + 1) * (q.choose i : ℤ) * schreierCount p q (n - i)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  rw [hsign, ← sub_eq_add_neg] at hsum
  exact (sub_eq_iff_eq_add.mp hsum.symm).trans (add_comm _ _)

end

end MetaMathlibExt
