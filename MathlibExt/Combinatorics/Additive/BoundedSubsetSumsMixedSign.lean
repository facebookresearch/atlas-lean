/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Additive.YangChen
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums

/-!
# Sharp lower bound for bounded subset sums of mixed-sign integers

For a finite set of nonzero integers with `n` negative and `p` positive elements, assume
`1 ≤ n ≤ p`, `1 ≤ α` and `α + β + 1 ≤ n + p` for natural numbers `α` and `β`.
Padding the sums of subsets of sizes `α` through `n + p - β` with zeros gives a fixed-length
sumset. The Yang–Chen bound evaluates to Mistri's six-case formula, with equality for the
consecutive integers from `-n` through `p` with zero removed.

For a finite set containing $0$, with `n` negative and `p` positive elements, assume
`1 ≤ n ≤ p`, `1 ≤ α` and `α + β ≤ n + p`. The zero coordinate now absorbs padding for
subsets of at least `α - 1` nonzero elements. The sharp bound is attained at the full interval
from `-n` through `p`.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
  INTEGERS 24 (2024), Article A116, pp. 1–35, Lemmas 1–3 and Theorems 2, 7 and 8
  (Theorem 8, pp. 11–15).
* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Section 2 (sharp lower bound).
* Himanshu Kumar Dwivedi and Raj Kumar Mistri, *Direct and inverse problems for subset sums with
  certain restrictions*, INTEGERS 22 (2022), Article A112, Lemma 3 (p. 7): permuting the set and
  the multiplicities together does not change the generalized h-fold sumset. The proof applies it
  through `generalizedHFoldSumset_comp_perm` when reordering the padded set.
-/

namespace MetaMathlibExt

open Finset

-- The distinguished coordinate has one slot plus the extra padding slots.
private def paddedCapacity {k : ℕ} (z : Fin k) (extra : ℕ) (i : Fin k) : ℕ :=
  1 + if i = z then extra else 0

private def triangle (x : ℤ) : ℤ := x * (x + 1) / 2

private lemma triangle_reflect (x : ℤ) : triangle (-x - 1) = triangle x := by
  unfold triangle
  congr 1
  ring

private lemma triangle_succ (x : ℤ) : triangle (x + 1) = triangle x + (x + 1) := by
  unfold triangle
  rw [show (x + 1) * (x + 1 + 1) = x * (x + 1) + (x + 1) * 2 by ring,
    Int.add_mul_ediv_right _ _ (by decide)]

private lemma sum_range_centered (m : ℕ) (z : ℤ) :
    (∑ i ∈ range m, ((i : ℤ) - z)) = triangle (m - 1 - z) - triangle z := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty, Nat.cast_zero, zero_sub]
    rw [show (-1 : ℤ) - z = -z - 1 by ring, triangle_reflect, sub_self]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ,
      show (m : ℤ) + 1 - 1 - z = ((m : ℤ) - 1 - z) + 1 by ring, triangle_succ]
    ring

private lemma sum_fin_prefix {k m : ℕ} {M : Type*} [AddCommMonoid M] (hm : m ≤ k) (f : ℕ → M) :
    (∑ i : Fin k with i.val < m, f i.val) = ∑ j ∈ range m, f j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < m then f j else 0), ← sum_filter]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  omega

private lemma sum_paddedCapacity_prefix {k : ℕ} (z : Fin k) (extra m : ℕ) (hm : m ≤ k) :
    (∑ i : Fin k with i.val < m, paddedCapacity z extra i) =
      m + if z.val < m then extra else 0 := by
  simp only [paddedCapacity, sum_add_distrib, sum_ite_eq', mem_filter, mem_univ, true_and]
  rw [sum_fin_prefix hm (fun _ => (1 : ℕ))]
  simp

-- This is the low endpoint term of Yang–Chen, translated so index z has weight zero.
private def leftEnd {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (z : Fin k) : ℤ :=
  let pre (m : ℕ) := ∑ i : Fin k with i.val < m, r i
  let m := Nat.findGreatest (fun m => pre m ≤ h) k
  (∑ i : Fin k with i.val < m, ((i.val : ℤ) - z.val) * r i) +
    ((h : ℤ) - pre m) * ((m : ℤ) - z.val)

private lemma leftEnd_paddedCapacity {k α h : ℕ} (z : Fin k) (hα : α < h) (hk : h ≤ k) :
    leftEnd (paddedCapacity z (h - α - 1)) h z =
      triangle (z.val - h : ℕ) - triangle z.val + triangle (α - z.val : ℕ) := by
  -- The cutoff falls before, at, or after the padding coordinate.
  let m := if h < z.val then h else if α < z.val then z.val else α + 1
  have hm : m ≤ k := by
    dsimp only [m]
    split_ifs <;> omega
  have hcut : Nat.findGreatest
      (fun j => (∑ i : Fin k with i.val < j, paddedCapacity z (h - α - 1) i) ≤ h) k = m := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hm, fun _ => ?_, fun j hj hjk => ?_⟩
    · rw [sum_paddedCapacity_prefix _ _ _ hm]
      dsimp only [m]
      split_ifs <;> omega
    · rw [sum_paddedCapacity_prefix _ _ _ hjk]
      dsimp only [m] at hj
      split_ifs at hj ⊢ <;> omega
  have hweight (i : Fin k) : ((i.val : ℤ) - z.val) * paddedCapacity z (h - α - 1) i =
      (i.val : ℤ) - z.val := by
    by_cases hi : i = z
    · simp [hi]
    · simp [paddedCapacity, hi]
  dsimp only [leftEnd]
  rw [hcut, sum_paddedCapacity_prefix _ _ _ hm]
  simp only [hweight]
  rw [sum_fin_prefix hm fun j => (j : ℤ) - z.val, sum_range_centered]
  have hT0 : triangle 0 = 0 := by decide
  by_cases hh : h < z.val
  · have he : (h : ℤ) - 1 - z.val = -(↑(z.val - h : ℕ) : ℤ) - 1 := by omega
    simp [m, hh, hh.asymm, he, triangle_reflect, show α - z.val = 0 by omega, hT0]
  · by_cases hz : α < z.val
    · have he : (z.val : ℤ) - 1 - z.val = -1 := by omega
      simp [m, hh, hz, he, show triangle (-1) = 0 by decide, hT0,
        show z.val - h = 0 by omega, show α - z.val = 0 by omega]
    · have he : (α : ℤ) - z.val = ↑(α - z.val : ℕ) := by omega
      have hs : α + 1 + (h - α - 1) = h := by omega
      simp [m, hh, hz, Nat.lt_succ_of_le (by omega : z.val ≤ α), hs, he,
        show z.val - h = 0 by omega, hT0]
      ring

-- Reversing the tuple and negating the centered weights converts the high endpoint to a low one.
private lemma yangChenBound_eq_leftEnds {k : ℕ} (r : Fin k → ℕ) (h : ℕ) (z : Fin k) :
    yangChenBound r h = -leftEnd (r ∘ Fin.rev) h z.rev - leftEnd r h z + 1 := by
  have hsuf (m : ℕ) : (∑ i : Fin k with k - m ≤ i.val, r i) =
      ∑ i : Fin k with i.val < m, (r ∘ Fin.rev) i := by
    simp only [sum_filter]
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k => if k - m ≤ i.val then r i else 0)]
    apply sum_congr rfl
    intro i _
    have hi : k - m ≤ i.rev.val ↔ i.val < m := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply, hi, Function.comp_apply]
  have hweighted (m : ℕ) : (∑ i : Fin k with k - m ≤ i.val, ((i.val : ℤ) - z.val) * r i) =
      -(∑ i : Fin k with i.val < m, ((i.val : ℤ) - z.rev.val) * (r ∘ Fin.rev) i) := by
    rw [← sum_neg_distrib]
    simp only [sum_filter]
    rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin k =>
      if k - m ≤ i.val then ((i.val : ℤ) - z.val) * r i else 0)]
    apply sum_congr rfl
    intro i _
    have hi : k - m ≤ i.rev.val ↔ i.val < m := by
      have := i.isLt
      simp only [Fin.val_rev]
      omega
    have hz : (i.rev.val : ℤ) - z.val = -((i.val : ℤ) - z.rev.val) := by
      have := i.isLt
      have := z.isLt
      simp only [Fin.val_rev]
      omega
    simp only [Fin.revPerm_apply, hi, hz, neg_mul, Function.comp_apply]
  let l := Nat.findGreatest (fun m => (∑ i : Fin k with i.val < m, r i) ≤ h) k
  let u := Nat.findGreatest (fun m => (∑ i : Fin k with i.val < m, (r ∘ Fin.rev) i) ≤ h) k
  have hu : u ≤ k := Nat.findGreatest_le _
  have hindex : ((k - u : ℕ) : ℤ) - 1 = z.val - ((u : ℤ) - z.rev.val) := by
    have := z.isLt
    simp only [Fin.val_rev]
    omega
  dsimp only [yangChenBound, leftEnd]
  simp only [hsuf]
  change _ = -((∑ i : Fin k with i.val < u, _) + _) - ((∑ i : Fin k with i.val < l, _) + _) + 1
  rw [neg_add, ← hweighted u, ← hsuf u, hindex]
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum]
  ring

private lemma yangChenBound_paddedCapacity (n p α h : ℕ) (hα : α < h) (hh : h ≤ n + p + 1) :
    let z : Fin (n + p + 1) := ⟨n, by omega⟩
    yangChenBound (paddedCapacity z (h - α - 1)) h =
      triangle p + triangle n + 1 - triangle (n - h : ℕ) - triangle (p - h : ℕ) -
        triangle (α - n : ℕ) - triangle (α - p : ℕ) := by
  dsimp only
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  have hz : z.rev.val = p := by simp [z, Fin.val_rev]
  have hrev : paddedCapacity z (h - α - 1) ∘ Fin.rev = paddedCapacity z.rev (h - α - 1) := by
    funext i
    have hi : i.rev = z ↔ i = z.rev := by rw [← Fin.rev_inj, Fin.rev_rev]
    simp only [Function.comp_apply, paddedCapacity, hi]
  rw [yangChenBound_eq_leftEnds _ _ z, hrev,
    leftEnd_paddedCapacity _ hα hh, leftEnd_paddedCapacity _ hα hh, hz]
  change _ = triangle p + triangle n + 1 - triangle (n - h : ℕ) - triangle (p - h : ℕ) -
    triangle (α - n : ℕ) - triangle (α - p : ℕ)
  change -(triangle (p - h : ℕ) - triangle p + triangle (α - p : ℕ)) -
    (triangle (n - h : ℕ) - triangle n + triangle (α - n : ℕ)) + 1 = _
  ring

private lemma mixedSignSubsetSumBound_eq_paddedCapacity (n p α β : ℕ) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p) :
    let h := n + p - β
    let z : Fin (n + p + 1) := ⟨n, by omega⟩
    mixedSignSubsetSumBound n p α β = yangChenBound (paddedCapacity z (h - α - 1)) h := by
  dsimp only
  rw [yangChenBound_paddedCapacity n p α (n + p - β) (by omega) (by omega)]
  let h := n + p - β
  have hh : (h : ℤ) = (n : ℤ) + p - β := by omega
  change _ = triangle p + triangle n + 1 - triangle (n - h : ℕ) - triangle (p - h : ℕ) -
    triangle (α - n : ℕ) - triangle (α - p : ℕ)
  have htriangle (x : ℤ) : x * (x + 1) / 2 = triangle x := rfl
  simp only [mixedSignSubsetSumBound, ← hh, htriangle]
  have hn₀ : h ≤ n → (↑(n - h : ℕ) : ℤ) = (β : ℤ) - p := by omega
  have hp₀ : h ≤ p → (↑(p - h : ℕ) : ℤ) = (β : ℤ) - n := by omega
  have hn₁ : n ≤ α → (↑(α - n : ℕ) : ℤ) = (α : ℤ) - n := by omega
  have hp₁ : p ≤ α → (↑(α - p : ℕ) : ℤ) = (α : ℤ) - p := by omega
  split_ifs
  all_goals
    first
    | omega
    | (first | rw [hn₀ (by omega)] | rw [show n - h = 0 by omega])
      (first | rw [hp₀ (by omega)] | rw [show p - h = 0 by omega])
      (first | rw [hn₁ (by omega)] | rw [show α - n = 0 by omega])
      (first | rw [hp₁ (by omega)] | rw [show α - p = 0 by omega])
      simp only [Nat.cast_zero, show triangle 0 = 0 by decide, sub_zero, sub_right_comm]

-- Move the distinguished zero to the first coordinate, as in the padding identities.
private def zeroFirst {k : ℕ} (z : Fin (k + 1)) : Equiv.Perm (Fin (k + 1)) :=
  (finSuccEquiv k).trans (finSuccEquiv' z).symm

private lemma cons_zero_eq_comp_zeroFirst {k : ℕ} (a : Fin (k + 1) → ℤ)
    (z : Fin (k + 1)) (hz : a z = 0) :
    Fin.cons 0 (a ∘ z.succAbove) = a ∘ zeroFirst z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [zeroFirst, hz]
  · simp [zeroFirst]

private lemma cons_capacity_eq_comp_zeroFirst {k : ℕ} (z : Fin (k + 1)) (extra : ℕ) :
    Fin.cons (1 + extra) (fun _ : Fin k => 1) = paddedCapacity z extra ∘ zeroFirst z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [zeroFirst, paddedCapacity, Fin.succAbove_ne]

-- Erase the distinguished zero to use Mistri's padding identity, then put its slots back at z.
private lemma boundedSubsetSums_eq_padded {k : ℕ} (a : Fin (k + 1) → ℤ) (ha : StrictMono a)
    (z : Fin (k + 1)) (hz : a z = 0) (α β : ℕ) (hαβ : α + β + 1 ≤ k) :
    boundedSubsetSums α β ((univ.image a).erase 0) =
      generalizedHFoldSumset a (paddedCapacity z (k - β - α - 1)) (k - β) := by
  let b := a ∘ z.succAbove
  have hb0 (i : Fin k) : b i ≠ 0 := by
    change a (z.succAbove i) ≠ 0
    rw [← hz]
    exact fun h => Fin.succAbove_ne z i (ha.injective h)
  have hA : (univ.image a).erase 0 = univ.image b := by
    ext x
    simp only [mem_erase, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hx, i, rfl⟩
      have hi : i ≠ z := fun he => hx (he ▸ hz)
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact ⟨j, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨hb0 i, z.succAbove i, rfl⟩
  rw [hA, boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_not_mem b
    (ha.injective.comp (Fin.strictMono_succAbove _).injective) hb0 α β hαβ,
    show k - α - β = 1 + (k - β - α - 1) by omega,
    cons_zero_eq_comp_zeroFirst a z hz, cons_capacity_eq_comp_zeroFirst,
    generalizedHFoldSumset_comp_perm]

private lemma sign_cards_of_erased_image {k : ℕ} (a : Fin k → ℤ) (ha : StrictMono a)
    (z : Fin k) (hz : a z = 0) :
    (((univ.image a).erase 0).filter (· < 0)).card = z.val ∧
      (((univ.image a).erase 0).filter (0 < ·)).card = k - 1 - z.val := by
  constructor <;> rw [filter_erase, erase_eq_of_notMem (by simp), filter_image,
    card_image_of_injective _ ha.injective]
  · rw [show univ.filter (fun i => a i < 0) = Iio z by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Iio, ← hz, ha.lt_iff_lt], Fin.card_Iio]
  · rw [show univ.filter (fun i => 0 < a i) = Ioi z by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_Ioi, ← hz, ha.lt_iff_lt], Fin.card_Ioi]

private lemma card_eq_add_of_sign_cards (A : Finset ℤ) (hA0 : 0 ∉ A) {n p : ℕ}
    (hnA : (A.filter (· < 0)).card = n) (hpA : (A.filter (0 < ·)).card = p) :
    A.card = n + p := by
  have hfilter : A.filter (fun x => ¬ x < 0) = A.filter (0 < ·) := by
    apply filter_congr
    intro x hx
    have hx0 : x ≠ 0 := fun he => hA0 (he ▸ hx)
    omega
  rw [← card_filter_add_card_filter_not (s := A) (p := fun x => x < 0), hfilter, hnA, hpA]

/-- **Lower bound for bounded subset sums of a mixed-sign set.** Let $n$, $p$, $\alpha$, $\beta$ be
natural numbers with $1 \le n \le p$, $1 \le \alpha$ and $\alpha + \beta + 1 \le n + p$, and let
$L_{n,p}(\alpha, \beta)$ be the mixed-sign subset-sum bound. For a finite set $A$ of integers write
$\Sigma_\alpha^\beta(A)$ for the set of sums of subsets $B \subseteq A$ with
$\alpha \le |B| \le |A| - \beta$. Every finite set $A$ of nonzero integers with exactly $n$
negative and exactly $p$ positive elements satisfies
$|\Sigma_\alpha^\beta(A)| \ge L_{n,p}(\alpha, \beta)$, and some such set $A$ attains equality.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 7 (`integers-2024-A116-thm-7`). -/
public theorem card_boundedSubsetSums_ge_mixedSign (n p α β : ℕ) (hn : 1 ≤ n)
    (hnp : n ≤ p) (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p) :
    (∀ A : Finset ℤ, 0 ∉ A → (A.filter (· < 0)).card = n → (A.filter (0 < ·)).card = p →
      mixedSignSubsetSumBound n p α β ≤ (boundedSubsetSums α β A).card) ∧
    ∃ A : Finset ℤ, 0 ∉ A ∧ (A.filter (· < 0)).card = n ∧ (A.filter (0 < ·)).card = p ∧
      ((boundedSubsetSums α β A).card : ℤ) = mixedSignSubsetSumBound n p α β := by
  let h := n + p - β
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  let r := paddedCapacity z (h - α - 1)
  have hr (i : Fin (n + p + 1)) : 0 < r i := by simp [r, paddedCapacity]
  have hsum : h ≤ ∑ i, r i := by
    have hs := sum_paddedCapacity_prefix z (h - α - 1) (n + p + 1) le_rfl
    simp only [Fin.is_lt, filter_true, ite_true] at hs
    change ∑ i, r i = _ at hs
    omega
  have hbound : mixedSignSubsetSumBound n p α β = yangChenBound r h :=
    mixedSignSubsetSumBound_eq_paddedCapacity n p α β hn hnp hα hαβ
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega) hsum
  rw [hbound]
  constructor
  · intro A hA0 hnA hpA
    have hcard := card_eq_add_of_sign_cards A hA0 hnA hpA
    let a := (insert 0 A).orderEmbOfFin (k := n + p + 1) (by
      rw [card_insert_of_notMem hA0, hcard])
    have himage : univ.image a = insert 0 A := image_orderEmbOfFin_univ ..
    have herase : (univ.image a).erase 0 = A := by simp [himage, hA0]
    have hzero : 0 ∈ univ.image a := by simp [himage]
    obtain ⟨j, _, hj⟩ := mem_image.mp hzero
    have hjz : j = z := by
      apply Fin.ext
      simpa only [herase, hnA] using (sign_cards_of_erased_image a a.strictMono j hj).1.symm
    subst j
    rw [← herase, boundedSubsetSums_eq_padded a a.strictMono z hj α β hαβ]
    exact hlower a a.strictMono
  · let a (i : Fin (n + p + 1)) : ℤ := (i.val : ℤ) - n
    have ha : StrictMono a := fun _ _ hij => sub_lt_sub_right (by exact_mod_cast hij) _
    have hz : a z = 0 := sub_self _
    obtain ⟨hneg, hpos⟩ := sign_cards_of_erased_image a ha z hz
    have hpos' : n + p + 1 - 1 - z.val = p := by simp [z]
    refine ⟨(univ.image a).erase 0, notMem_erase _ _, hneg, hpos.trans hpos', ?_⟩
    rw [boundedSubsetSums_eq_padded a ha z hz α β hαβ]
    change ((generalizedHFoldSumset (fun i => (i.val : ℤ) - n) r h).card : ℤ) = _
    rw [card_generalizedHFoldSumset_sub_const]
    exact heq

-- Apply the padding identity to the same set, with its zero at the first coordinate.
private lemma boundedSubsetSums_eq_padded_of_zero_mem {k : ℕ} (a : Fin (k + 1) → ℤ)
    (ha : StrictMono a) (z : Fin (k + 1)) (hz : a z = 0) (α β : ℕ)
    (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ k + 1) :
    boundedSubsetSums α β (univ.image a) =
      generalizedHFoldSumset a (paddedCapacity z (k + 1 - β - α)) (k + 1 - β) := by
  let b := a ∘ z.succAbove
  have hb0 (i : Fin k) : b i ≠ 0 := by
    change a (z.succAbove i) ≠ 0
    rw [← hz]
    exact fun h => Fin.succAbove_ne z i (ha.injective h)
  have hperm := cons_zero_eq_comp_zeroFirst a z hz
  have hA : univ.image (Fin.cons 0 b) = univ.image a := by
    rw [hperm, ← image_image, image_univ_of_surjective (zeroFirst z).surjective]
  rw [← hA, boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_mem b
    (ha.injective.comp (Fin.strictMono_succAbove _).injective) hb0 α β hα (by omega) (by omega),
    show k + 1 - α - β + 1 = 1 + (k + 1 - β - α) by omega,
    hperm, cons_capacity_eq_comp_zeroFirst, generalizedHFoldSumset_comp_perm]

/-- **Lower bound for subset sums of a mixed-sign set containing zero.** Let $n, p, \alpha, \beta$
be natural numbers with $1 \le n \le p$, $1 \le \alpha$ and $\alpha + \beta \le n + p$. Every
finite set $A$ of integers that contains $0$, exactly $n$ negative integers and exactly $p$
positive integers satisfies $|\Sigma^{\beta}_{\alpha}(A)| \ge L_0(\alpha, \beta, A)$, and some
such set $A$ attains equality. Here $\Sigma^{\beta}_{\alpha}(A)$ is the set of sums of subsets
$B \subseteq A$ with $\alpha \le |B| \le |A| - \beta$, and $L_0(\alpha, \beta, A)$ is the
mixed-sign bound with zero, which depends only on $n$, $p$, $\alpha$ and $\beta$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 8 (`integers-2024-A116-thm-8`). -/
public theorem card_boundedSubsetSums_ge_mixedSign_zero (n p α β : ℕ) (hn : 1 ≤ n)
    (hnp : n ≤ p) (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ n + p + 1) :
    (∀ A : Finset ℤ, 0 ∈ A → (A.filter (· < 0)).card = n → (A.filter (0 < ·)).card = p →
      mixedSignZeroSubsetSumBound n p α β ≤ (boundedSubsetSums α β A).card) ∧
    ∃ A : Finset ℤ, 0 ∈ A ∧ (A.filter (· < 0)).card = n ∧ (A.filter (0 < ·)).card = p ∧
      ((boundedSubsetSums α β A).card : ℤ) = mixedSignZeroSubsetSumBound n p α β := by
  let h := n + p + 1 - β
  let z : Fin (n + p + 1) := ⟨n, by omega⟩
  let r := paddedCapacity z (h - α)
  have hr (i : Fin (n + p + 1)) : 0 < r i := by simp [r, paddedCapacity]
  have hsum : h ≤ ∑ i, r i := by
    have hs := sum_paddedCapacity_prefix z (h - α) (n + p + 1) le_rfl
    simp only [Fin.is_lt, filter_true, ite_true] at hs
    change ∑ i, r i = _ at hs
    omega
  have hbound : mixedSignZeroSubsetSumBound n p α β = yangChenBound r h := by
    have hshift : h - α = h - (α - 1) - 1 := by omega
    rw [mixedSignZeroSubsetSumBound_eq_triangular n p α β hn hnp hα hαβ]
    change _ = yangChenBound (paddedCapacity z (h - α)) h
    rw [hshift, yangChenBound_paddedCapacity n p (α - 1) h (by omega) (by omega)]
    rfl
  obtain ⟨hlower, heq⟩ :=
    yangChen_card_generalizedHFoldSumset_ge_and_eq_indices r hr h (by omega) hsum
  have hfilter (A : Finset ℤ) (P : ℤ → Prop) [DecidablePred P] (hP : ¬P 0) :
      (A.erase 0).filter P = A.filter P := by
    rw [filter_erase, erase_eq_of_notMem (by simp [hP])]
  rw [hbound]
  constructor
  · intro A hA0 hnA hpA
    have hcard : A.card = n + p + 1 := by
      have hc := card_eq_add_of_sign_cards (A.erase 0) (notMem_erase _ _)
        (by rw [hfilter A _ (by decide), hnA]) (by rw [hfilter A _ (by decide), hpA])
      rw [card_erase_of_mem hA0] at hc
      have := card_pos.mpr ⟨0, hA0⟩
      omega
    let a := A.orderEmbOfFin hcard
    have himage : univ.image a = A := image_orderEmbOfFin_univ ..
    obtain ⟨j, _, hj⟩ := mem_image.mp (himage ▸ hA0 : 0 ∈ univ.image a)
    have hjz : j = z := by
      apply Fin.ext
      have hneg := (sign_cards_of_erased_image a a.strictMono j hj).1
      rw [himage, hfilter A (· < 0) (by decide), hnA] at hneg
      exact hneg.symm
    subst j
    rw [← himage, boundedSubsetSums_eq_padded_of_zero_mem a a.strictMono z hj α β hα hαβ]
    exact hlower a a.strictMono
  · let a (i : Fin (n + p + 1)) : ℤ := (i.val : ℤ) - n
    have ha : StrictMono a := fun _ _ hij => sub_lt_sub_right (by exact_mod_cast hij) _
    have hz : a z = 0 := sub_self _
    obtain ⟨hneg, hpos⟩ := sign_cards_of_erased_image a ha z hz
    rw [hfilter _ _ (by decide)] at hneg hpos
    have hp' : n + p + 1 - 1 - z.val = p := by simp [z]
    refine ⟨univ.image a, mem_image.mpr ⟨z, mem_univ _, hz⟩, hneg, hpos.trans hp', ?_⟩
    rw [boundedSubsetSums_eq_padded_of_zero_mem a ha z hz α β hα hαβ]
    change ((generalizedHFoldSumset (fun i => (i.val : ℤ) - n) r h).card : ℤ) = _
    rw [card_generalizedHFoldSumset_sub_const]
    exact heq

end MetaMathlibExt
