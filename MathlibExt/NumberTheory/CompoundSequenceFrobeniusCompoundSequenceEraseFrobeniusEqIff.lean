/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import MathlibExt.NumberTheory.CompoundSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Deletions from compound sequences that preserve the Frobenius number

Deleting a generator preserves the Frobenius number precisely when its corresponding
`a` parameter is one, under the positivity, coprimality and remaining-gcd hypotheses.

Edgar Federico Elizeche and Amitabha Tripathi, *A Note on Deletions from Compound
Sequences That Leave the Frobenius Number Invariant*, INTEGERS 25 (2025), Article A6,
Theorem 4.
-/

namespace MetaMathlibExt

open Finset

private def mergeParameter (v : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if i < j then v i else if i = j then v j * v (j + 1) else v (i + 1)

private theorem merge_prefix (v : ℕ → ℕ) (j k : ℕ) (hj : 0 < j) :
    ∏ i ∈ Icc 1 k, mergeParameter v j i =
      if k < j then ∏ i ∈ Icc 1 k, v i else ∏ i ∈ Icc 1 (k + 1), v i := by
  induction k with
  | zero => simp [hj]
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases hk : k + 1 < j
    · rw [ite_eq_left hk, prod_Icc_succ_top (by omega : 1 ≤ k + 1),
        ih, ite_eq_left (by omega : k < j)]
      simp [mergeParameter, hk]
    · rw [ite_eq_right hk]
      by_cases he : k + 1 = j
      · rw [ih, ite_eq_left (by omega : k < j),
          prod_Icc_succ_top (by omega : 1 ≤ k + 1 + 1),
          prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
        simp [mergeParameter, he, mul_assoc]
      · rw [ih, ite_eq_right (by omega : ¬ k < j),
          prod_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
        simp [mergeParameter, hk, he]

private theorem merge_suffix (v : ℕ → ℕ) (j k m : ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (hk : k ≤ m) (hv : ∀ i ∈ Icc 1 (m + 1), 0 < v i) :
    ∏ i ∈ Ioc k m, mergeParameter v j i =
      if k < j then ∏ i ∈ Ioc k (m + 1), v i else ∏ i ∈ Ioc (k + 1) (m + 1), v i := by
  have ht := merge_prefix v j m hj
  rw [ite_eq_right (by omega : ¬ m < j)] at ht
  have hp := merge_prefix v j k hj
  have hs := prod_Ioc_consecutive (mergeParameter v j) (Nat.zero_le k) hk
  simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at hs
  rw [ht, hp] at hs
  by_cases hkj : k < j
  · rw [ite_eq_left hkj] at hs ⊢
    have he := prod_Ioc_consecutive v (Nat.zero_le k) (by omega : k ≤ m + 1)
    simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at he
    have hp : 0 < ∏ i ∈ Icc 1 k, v i := prod_pos fun i hi ↦ hv i
      (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by omega)⟩)
    apply mul_left_cancel₀ hp.ne'
    simpa only [← Icc_add_one_left_eq_Ioc] using hs.trans he.symm
  · rw [ite_eq_right hkj] at hs ⊢
    have he := prod_Ioc_consecutive v (Nat.zero_le (k + 1)) (by omega : k + 1 ≤ m + 1)
    simp only [← Icc_add_one_left_eq_Ioc, Nat.zero_add] at he
    have hp : 0 < ∏ i ∈ Icc 1 (k + 1), v i := prod_pos fun i hi ↦ hv i
      (mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans (by omega)⟩)
    apply mul_left_cancel₀ hp.ne'
    simpa only [← Icc_add_one_left_eq_Ioc] using hs.trans he.symm

private theorem merge_term (m j k : ℕ) (a b : ℕ → ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (hk : k ≤ m) (ha : ∀ i ∈ Icc 1 (m + 1), 0 < a i) :
    compoundSequence m (mergeParameter a j) (mergeParameter b j) k =
      compoundSequence (m + 1) a b (if k < j then k else k + 1) := by
  rw [compoundSequence, merge_prefix b j k hj, merge_suffix a j k m hj hjm hk ha]
  by_cases hkj : k < j <;> simp [hkj, compoundSequence]

private theorem merge_hab (m j : ℕ) (a b : ℕ → ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (hab : ∀ i ∈ Icc 1 (m + 1), 0 < a i ∧ a i < b i) :
    ∀ i ∈ Icc 1 m, 0 < mergeParameter a j i ∧
      mergeParameter a j i < mergeParameter b j i := by
  intro i hi
  obtain ⟨hi1, him⟩ := mem_Icc.mp hi
  by_cases hij : i < j
  · simpa [mergeParameter, hij] using hab i (mem_Icc.mpr ⟨hi1, by omega⟩)
  · by_cases he : i = j
    · obtain ⟨ha, hb⟩ := hab j (mem_Icc.mpr ⟨hj, by omega⟩)
      obtain ⟨ha', hb'⟩ := hab (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      simp only [mergeParameter, ite_eq_right hij, ite_eq_left he]
      exact ⟨Nat.mul_pos ha ha', Nat.mul_lt_mul_of_lt_of_le hb (Nat.le_of_lt hb') (ha'.trans hb')⟩
    · simpa [mergeParameter, hij, he] using hab (i + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)

private theorem merge_hcop (m j : ℕ) (a b : ℕ → ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (hcop : ∀ i ∈ Icc 1 (m + 1), ∀ k ∈ Icc 1 (m + 1), k ≤ i → Nat.Coprime (a i) (b k))
    (hextra : Nat.Coprime (a j) (b (j + 1))) :
    ∀ i ∈ Icc 1 m, ∀ k ∈ Icc 1 m, k ≤ i →
      Nat.Coprime (mergeParameter a j i) (mergeParameter b j k) := by
  intro i hi k hk hki
  obtain ⟨hi1, him⟩ := mem_Icc.mp hi
  obtain ⟨hk1, hkm⟩ := mem_Icc.mp hk
  have hc (p q : ℕ) (hp : 1 ≤ p) (hpm : p ≤ m + 1) (hq : 1 ≤ q)
      (hqm : q ≤ m + 1) (hqp : q ≤ p) : Nat.Coprime (a p) (b q) :=
    hcop p (mem_Icc.mpr ⟨hp, hpm⟩) q (mem_Icc.mpr ⟨hq, hqm⟩) hqp
  simp only [mergeParameter]
  split_ifs with hij hkj hke hie hkj hke
  all_goals try simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
  all_goals repeat' constructor
  all_goals first | exact hextra | apply hc <;> omega

private theorem sum_skip (f : ℕ → ℤ) (j k : ℕ) (hj : 0 < j) :
    ∑ i ∈ Icc 1 k, f (if i < j then i else i + 1) =
      if k < j then ∑ i ∈ Icc 1 k, f i else (∑ i ∈ Icc 1 (k + 1), f i) - f j := by
  induction k with
  | zero => simp [hj]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    by_cases hk : k + 1 < j
    · rw [ite_eq_left hk, sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        ih, ite_eq_left (by omega : k < j)]
      simp [hk]
    · rw [ite_eq_right hk]
      by_cases he : k + 1 = j
      · rw [ih, ite_eq_left (by omega : k < j),
          sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1),
          sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        simp only [ite_eq_right hk]
        rw [he]
        ring
      · rw [ih, ite_eq_right (by omega : ¬ k < j),
          sum_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
        simp only [ite_eq_right hk]
        ring

private theorem adjacent_relation (n k : ℕ) (a b : ℕ → ℕ) (hk : k < n) :
    a (k + 1) * compoundSequence n a b (k + 1) =
      b (k + 1) * compoundSequence n a b k := by
  have hs := prod_Ioc_consecutive a (Nat.le_succ k) (by omega : k + 1 ≤ n)
  rw [Nat.Ioc_succ_singleton, prod_singleton] at hs
  rw [compoundSequence, compoundSequence, prod_Icc_succ_top (by omega : 1 ≤ k + 1), ← hs]
  ring

private theorem merge_sum (m j : ℕ) (a b : ℕ → ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (ha : ∀ i ∈ Icc 1 (m + 1), 0 < a i) :
    (∑ i ∈ Icc 1 m, ((mergeParameter a j i : ℤ) - 1) *
      compoundSequence m (mergeParameter a j) (mergeParameter b j) i) =
    (∑ i ∈ Icc 1 (m + 1), ((a i : ℤ) - 1) * compoundSequence (m + 1) a b i) +
      ((a j : ℤ) - 1) * ((b (j + 1) : ℤ) - 1) * compoundSequence (m + 1) a b j := by
  let c := compoundSequence (m + 1) a b
  let f := fun i ↦ ((a i : ℤ) - 1) * c i
  let d := ((a j : ℤ) - 1) * ((a (j + 1) : ℤ) * c (j + 1) - c j)
  have hd : d = ((a j : ℤ) - 1) * ((b (j + 1) : ℤ) - 1) * c j := by
    have hr : (a (j + 1) : ℤ) * c (j + 1) = (b (j + 1) : ℤ) * c j := by
      exact_mod_cast adjacent_relation (m + 1) j a b (by omega)
    dsimp only [d]
    rw [hr]
    ring
  have he (i : ℕ) (hi : i ∈ Icc 1 m) :
      ((mergeParameter a j i : ℤ) - 1) *
        compoundSequence m (mergeParameter a j) (mergeParameter b j) i =
      f (if i < j then i else i + 1) + if i = j then f j + d else 0 := by
    rw [merge_term m j i a b hj hjm (mem_Icc.mp hi).2 ha]
    by_cases hij : i < j
    · simp [f, c, mergeParameter, hij, show i ≠ j by omega]
    · by_cases hie : i = j
      · subst i
        simp only [mergeParameter, hij, ↓reduceIte, Nat.cast_mul]
        dsimp only [f, d, c]
        ring
      · simp [f, c, mergeParameter, hij, hie]
  rw [sum_congr rfl he, sum_add_distrib, sum_skip f j m hj,
    ite_eq_right (by omega : ¬ m < j)]
  have hjmem : j ∈ Icc 1 m := mem_Icc.mpr ⟨hj, hjm⟩
  simp only [sum_ite_eq', hjmem, ite_true]
  dsimp only [f]
  rw [hd]
  ring

private theorem merge_generators (m j : ℕ) (a b : ℕ → ℕ) (hj : 0 < j) (hjm : j ≤ m)
    (ha : ∀ i ∈ Icc 1 (m + 1), 0 < a i) :
    (range (m + 1)).image (compoundSequence m (mergeParameter a j) (mergeParameter b j)) =
      ((range (m + 2)).erase j).image (compoundSequence (m + 1) a b) := by
  ext s
  simp only [mem_image, mem_erase, mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨if k < j then k else k + 1, ?_, ?_⟩
    · by_cases hkj : k < j <;> simp only [hkj, ↓reduceIte] <;> omega
    · exact (merge_term m j k a b hj hjm (by omega) ha).symm
  · rintro ⟨i, ⟨hij, hi⟩, rfl⟩
    by_cases hlt : i < j
    · refine ⟨i, by omega, ?_⟩
      simpa only [hlt, ite_true] using merge_term m j i a b hj hjm (by omega) ha
    · refine ⟨i - 1, by omega, ?_⟩
      simpa only [show ¬ i - 1 < j by omega, ite_false, Nat.sub_add_cancel (by omega : 1 ≤ i)]
        using merge_term m j (i - 1) a b hj hjm (by omega) ha

private theorem redundant_closure (n j : ℕ) (a b : ℕ → ℕ) (hj : j ≤ n)
    (hjpos : 0 < j) (haj : a j = 1) :
    AddSubmonoid.closure ((((range (n + 1)).erase j).image (compoundSequence n a b) :
      Finset ℕ) : Set ℕ) =
    AddSubmonoid.closure (((range (n + 1)).image (compoundSequence n a b) : Finset ℕ) : Set ℕ) := by
  let S := AddSubmonoid.closure ((((range (n + 1)).erase j).image (compoundSequence n a b) :
    Finset ℕ) : Set ℕ)
  apply le_antisymm
  · apply AddSubmonoid.closure_mono
    exact image_subset_image (erase_subset j (range (n + 1)))
  · apply AddSubmonoid.closure_le.mpr
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    by_cases hij : i = j
    · subst i
      have hm : compoundSequence n a b (j - 1) ∈ S := by
        apply AddSubmonoid.subset_closure
        apply mem_image_of_mem
        simp only [mem_erase, mem_range]
        omega
      have he : compoundSequence n a b j = b j * compoundSequence n a b (j - 1) := by
        simpa only [Nat.sub_add_cancel hjpos, haj, one_mul] using
          adjacent_relation n (j - 1) a b (by omega)
      rw [he]
      exact S.nsmul_mem hm (b j)
    · apply AddSubmonoid.subset_closure
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hij, hi⟩)

/-- **Deletions from a compound sequence that keep the Frobenius number.** Let $n$ be a natural
number and let $(a_i)_{i \ge 0}$ and $(b_i)_{i \ge 0}$ be sequences of natural numbers with
$0 < a_i < b_i$ for $1 \le i \le n$ and $\gcd(a_i, b_j) = 1$ whenever $1 \le j \le i \le n$; let
$c_0, \dots, c_n$ be their compound sequence. Let $0 \le j \le n$ and suppose that the terms
$c_i$ with $0 \le i \le n$ and $i \ne j$ have greatest common divisor $1$. Let $S$ be the
additive submonoid of $\mathbb{N}$ generated by $c_0, \dots, c_n$ and $S^\star$ the one
generated by the $c_i$ with $0 \le i \le n$ and $i \ne j$. Then some integer is both the largest
integer not in $S^\star$ and the largest integer not in $S$, that is, $S^\star$ and $S$ have the
same Frobenius number, if and only if $a_j = 1$.

Source: Edgar Federico Elizeche and Amitabha Tripathi, *A Note on Deletions from Compound
Sequences That Leave the Frobenius Number Invariant*, INTEGERS 25 (2025), Article A6,
Theorem 4 (`integers-2025-A6-thm-4`). -/
public theorem compoundSequence_erase_frobenius_eq_iff (n : ℕ) (a b : ℕ → ℕ)
    (hab : ∀ i ∈ Finset.Icc 1 n, 0 < a i ∧ a i < b i)
    (hcop : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, j ≤ i → Nat.Coprime (a i) (b j))
    (j : ℕ) (hj : j ≤ n)
    (hgcd : ((Finset.range (n + 1)).erase j).gcd (compoundSequence n a b) = 1) :
    (∃ F : ℤ,
      IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure ((((Finset.range (n + 1)).erase j).image
        (compoundSequence n a b) : Finset ℕ) : Set ℕ), (s : ℤ) ≠ m} F ∧
      IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure (((Finset.range (n + 1)).image
        (compoundSequence n a b) : Finset ℕ) : Set ℕ), (s : ℤ) ≠ m} F) ↔ a j = 1
    := by
  classical
  have hn : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst n
    have hj0 : j = 0 := by omega
    subst j
    simp at hgcd
  let G : Set ℕ := ((((range (n + 1)).erase j).image (compoundSequence n a b) : Finset ℕ) : Set ℕ)
  have hg : Nat.setGcd G = 1 := by
    apply Nat.dvd_one.mp
    rw [← hgcd]
    apply Finset.dvd_gcd
    intro i hi
    exact Nat.setGcd_dvd_of_mem (mem_image_of_mem _ hi)
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge G
  have hfinite : (AddSubmonoid.closure G : Set ℕ)ᶜ.Finite := by
    apply (Set.finite_lt_nat N).subset
    intro s hs
    change s < N
    by_contra! hge
    exact hs (hN s hge (hg ▸ one_dvd _))
  have hcases := (compoundSequence_erase_cofinite_iff n hn a b hab hcop j hj).mp hfinite
  have hjpos : 0 < j := by
    rcases hcases with h | ⟨rfl, _⟩
    · exact h.1
    · omega
  constructor
  · rintro ⟨F, hstar, hfull⟩
    rcases hcases with ⟨_, hjlt, hextra⟩ | ⟨_, haj⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hjm : j ≤ m := by omega
      have ha : ∀ i ∈ Icc 1 (m + 1), 0 < a i := fun i hi ↦ (hab i hi).1
      have hmerged := (compoundSequence_apery_and_frobenius m (mergeParameter a j)
        (mergeParameter b j) (merge_hab m j a b hjpos hjm hab)
        (merge_hcop m j a b hjpos hjm hcop hextra)).2
      rw [merge_generators m j a b hjpos hjm ha] at hmerged
      have hzero : compoundSequence m (mergeParameter a j) (mergeParameter b j) 0 =
          compoundSequence (m + 1) a b 0 := by
        simpa only [hjpos, ite_true] using merge_term m j 0 a b hjpos hjm (by omega) ha
      rw [merge_sum m j a b hjpos hjm ha, hzero] at hmerged
      have hfull' := (compoundSequence_apery_and_frobenius (m + 1) a b hab hcop).2
      have he := hstar.unique hmerged
      have he' := hfull.unique hfull'
      have hd : ((a j : ℤ) - 1) * ((b (j + 1) : ℤ) - 1) *
          compoundSequence (m + 1) a b j = 0 := by
        linarith
      have hb : (b (j + 1) : ℤ) - 1 ≠ 0 := by
        have := hab (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
      have hc : (compoundSequence (m + 1) a b j : ℤ) ≠ 0 := by
        apply Nat.cast_ne_zero.mpr
        apply ne_of_gt
        unfold compoundSequence
        apply mul_pos
        · apply prod_pos
          intro i hi
          obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
          exact (hab i (mem_Icc.mpr ⟨hi1, by omega⟩)).1.trans
            (hab i (mem_Icc.mpr ⟨hi1, by omega⟩)).2
        · apply prod_pos
          intro i hi
          obtain ⟨hji, hin⟩ := mem_Ioc.mp hi
          exact ha i (mem_Icc.mpr ⟨by omega, hin⟩)
      have haj : (a j : ℤ) - 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hc)).resolve_right hb
      omega
    · exact haj
  · intro haj
    have hclosure := redundant_closure n j a b hj hjpos haj
    obtain ⟨_, hF⟩ := compoundSequence_apery_and_frobenius n a b hab hcop
    exact ⟨_, hclosure.symm ▸ hF, hF⟩


/-- **The minimal generating set as the least Frobenius-preserving subset.** Let $n$ be a natural
number and let $a_1, \dots, a_n$ and $b_1, \dots, b_n$ be natural numbers with $0 < a_i < b_i$
for $1 \le i \le n$ and $\gcd(a_i, b_j) = 1$ whenever $1 \le j \le i \le n$; let
$C = \{c_0, \dots, c_n\}$ be the set of terms of their compound sequence and $S$ the additive
submonoid of $\mathbb{N}$ generated by $C$. Say that a set $G$ of natural numbers has the same
Frobenius number as $S$ if some integer is both the largest integer not in the submonoid
generated by $G$ and the largest integer not in $S$. Let $M$ be the minimal generating set of
$S$, the set of nonzero elements of $S$ that are not a sum of two nonzero elements of $S$. Then
$M \subseteq C$ and $M$ has the same Frobenius number as $S$, and every subset $C' \subseteq C$
with the same Frobenius number as $S$ has at least as many elements as $M$, with the same number
of elements only if $C' = M$.

Source: Edgar Federico Elizeche and Amitabha Tripathi, *A Note on Deletions from Compound
Sequences That Leave the Frobenius Number Invariant*, INTEGERS 25 (2025), Article A6,
Theorem 6 (`integers-2025-A6-thm-6`). -/
public theorem compoundSequence_minimal_generating_set_least (n : ℕ) (a b : ℕ → ℕ)
    (hab : ∀ i ∈ Finset.Icc 1 n, 0 < a i ∧ a i < b i)
    (hcop : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, j ≤ i → Nat.Coprime (a i) (b j)) :
    let C : Finset ℕ := (Finset.range (n + 1)).image (compoundSequence n a b)
    let S := AddSubmonoid.closure (C : Set ℕ)
    let M : Set ℕ := {s | s ∈ S ∧ s ≠ 0 ∧ ∀ x ∈ S, ∀ y ∈ S, x + y = s → x = 0 ∨ y = 0}
    let SameF : Set ℕ → Prop := fun G => ∃ F : ℤ,
      IsGreatest {m : ℤ | ∀ s ∈ AddSubmonoid.closure G, (s : ℤ) ≠ m} F ∧
        IsGreatest {m : ℤ | ∀ s ∈ S, (s : ℤ) ≠ m} F
    (M ⊆ C ∧ SameF M) ∧
      ∀ C' ⊆ C, SameF C' → M.ncard ≤ C'.card ∧ (C'.card = M.ncard → (C' : Set ℕ) = M) := by
  classical
  intro C S M SameF
  let c := compoundSequence n a b
  have hMC : M ⊆ (C : Set ℕ) := by
    intro s hs
    obtain ⟨hs, hne, hsplit⟩ := hs
    induction hs using AddSubmonoid.closure_induction with
    | mem _ hg => exact hg
    | zero => exact (hne rfl).elim
    | add x y hx hy ix iy =>
      rcases hsplit x hx y hy rfl with rfl | rfl
      · simpa using iy (by simpa using hne) (by simpa using hsplit)
      · simpa using ix (by simpa using hne) (by simpa using hsplit)
  have hgen : AddSubmonoid.closure M = S := by
    refine le_antisymm (AddSubmonoid.closure_le.mpr (fun _ hs => hs.1)) ?_
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      by_cases hzero : s = 0
      · subst s
        exact (AddSubmonoid.closure M).zero_mem
      by_cases hm : s ∈ M
      · exact AddSubmonoid.subset_closure hm
      obtain ⟨x, hx, y, hy, hsum, hx₀, hy₀⟩ :
          ∃ x ∈ S, ∃ y ∈ S, x + y = s ∧ x ≠ 0 ∧ y ≠ 0 := by
        by_contra h
        apply hm
        refine ⟨hs, hzero, ?_⟩
        intro x hx y hy hsum
        by_cases hx₀ : x = 0
        · exact Or.inl hx₀
        · by_cases hy₀ : y = 0
          · exact Or.inr hy₀
          · exact (h ⟨x, hx, y, hy, hsum, hx₀, hy₀⟩).elim
      rw [← hsum]
      exact (AddSubmonoid.closure M).add_mem (ih x (by omega) hx) (ih y (by omega) hy)
  have hMF : SameF M := by
    have hF := (compoundSequence_apery_and_frobenius n a b hab hcop).2
    exact ⟨_, by simpa only [hgen] using hF, hF⟩
  refine ⟨⟨hMC, hMF⟩, ?_⟩
  intro C' hsub hF
  have hMC' : M ⊆ (C' : Set ℕ) := by
    intro s hs
    by_contra hmiss
    obtain ⟨j, hjmem, hj⟩ := Finset.mem_image.mp (hMC hs)
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hjmem)
    let D := (Finset.range (n + 1)).erase j
    let G : Set ℕ := (D.image c : Finset ℕ)
    have hleft : (C' : Set ℕ) ⊆ G := by
      intro z hz
      obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp (hsub hz)
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, hi⟩, hiz⟩
      rintro rfl
      exact hmiss (hj ▸ (hiz.symm ▸ hz))
    have hright : G ⊆ (C : Set ℕ) := fun _ hz =>
      Finset.image_subset_image (Finset.erase_subset j _) hz
    have hleft' := AddSubmonoid.closure_mono hleft
    have hright' := AddSubmonoid.closure_mono hright
    obtain ⟨F, hsmall, hfull⟩ := hF
    -- The intermediate generator set has the same largest gap by inclusion.
    have hmid : IsGreatest {m : ℤ | ∀ z ∈ AddSubmonoid.closure G, (z : ℤ) ≠ m} F :=
      ⟨fun z hz => hfull.1 z (hright' hz),
        fun m hm => hsmall.2 (fun z hz => hm z (hleft' hz))⟩
    have hlarge (t : ℕ) (ht : F < (t : ℤ)) : t ∈ AddSubmonoid.closure G := by
      by_contra hgap
      apply (not_le_of_gt ht) (hmid.2 ?_)
      intro z hz hzt
      have he : z = t := by exact_mod_cast hzt
      exact hgap (he ▸ hz)
    have hfinite : (AddSubmonoid.closure G : Set ℕ)ᶜ.Finite := by
      apply (Set.finite_lt_nat (F.toNat + 1)).subset
      intro t ht
      change t < F.toNat + 1
      by_contra! ht'
      exact ht (hlarge t (by omega))
    have hdvd (t : ℕ) (ht : t ∈ AddSubmonoid.closure G) : D.gcd c ∣ t := by
      induction ht using AddSubmonoid.closure_induction with
      | mem _ hz =>
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.gcd_dvd hi
      | zero => exact dvd_zero _
      | add _ _ _ _ hx hy => exact dvd_add hx hy
    let T := F.toNat + 1
    have hT := hdvd T (hlarge T (by dsimp [T]; omega))
    have hT' := hdvd (T + 1) (hlarge (T + 1) (by dsimp [T]; omega))
    have hgcd : D.gcd c = 1 := Nat.dvd_one.mp ((Nat.dvd_add_iff_right hT).mpr hT')
    have hn : 1 ≤ n := by
      by_contra hn
      have hn' : n = 0 := by omega
      have hj' : j = 0 := by omega
      simp [D, hn', hj'] at hgcd
    have hjpos : 0 < j := by
      rcases (compoundSequence_erase_cofinite_iff n hn a b hab hcop j hjn).mp hfinite with h | h
      · exact h.1
      · omega
    have ha : a j = 1 := (compoundSequence_erase_frobenius_eq_iff n a b hab hcop j hjn hgcd).mp
      ⟨F, hmid, hfull⟩
    -- Such a deletion can only remove a positive multiple of the preceding generator.
    let t := c (j - 1)
    have ht : t ∈ S := AddSubmonoid.subset_closure
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega : j - 1 < n + 1)))
    have hb : 1 < b j := by
      obtain ⟨h₁, h₂⟩ := hab j (Finset.mem_Icc.mpr ⟨hjpos, hjn⟩)
      omega
    have hrel : c j = b j * t := by
      simpa only [Nat.sub_add_cancel hjpos, ha, one_mul] using
        adjacent_relation n (j - 1) a b (by omega)
    have he : b j * t = s := hrel.symm.trans hj
    have ht₀ : t ≠ 0 := by
      intro h
      exact hs.2.1 (by simpa only [h, mul_zero] using he.symm)
    have hadd : t + (b j - 1) * t = s := by
      calc
        _ = (1 + (b j - 1)) * t := by rw [Nat.add_mul, one_mul]
        _ = b j * t := by rw [show 1 + (b j - 1) = b j by omega]
        _ = s := he
    have ht' : (b j - 1) * t ∈ S := S.nsmul_mem ht (b j - 1)
    exact (hs.2.2 t ht _ ht' hadd).elim ht₀
      (mul_ne_zero (by omega : b j - 1 ≠ 0) ht₀)
  refine ⟨?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hMC' C'.finite_toSet
  · intro he
    exact (Set.eq_of_subset_of_ncard_le hMC'
      ((Set.ncard_coe_finset C').trans he).le C'.finite_toSet).symm

end MetaMathlibExt
