/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# Finite-size existence of simple left-regular bipartite expanders

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Theorem 11.2.3, p. 205, and §11.6, pp. 226–228, prove an
asymptotic existence theorem by sampling with replacement. Here finite sufficient criteria are
derived for distinct neighbors sampled without replacement; the asymptotic parameter choices
are not established.
-/

public section

namespace MathlibExt.Combinatorics.Coding.RandomBipartiteExpansion

open Finset

variable {n m : ℕ}

private def tables (n m d : ℕ) : Finset (Fin n → Finset (Fin m)) :=
  Fintype.piFinset fun _ ↦ univ.powersetCard d

-- A cylinder of tables: the rows in S must stay inside T and the other rows are unrestricted.
private def trapped (d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :=
  Fintype.piFinset fun i ↦ if i ∈ S then T.powersetCard d else univ.powersetCard d

private theorem card_tables (n m d : ℕ) : (tables n m d).card = (m.choose d) ^ n := by
  simp [tables, Fintype.card_piFinset]

private theorem card_trapped (d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (trapped d S T).card = (T.card.choose d) ^ S.card * (m.choose d) ^ (n - S.card) := by
  rw [trapped, Fintype.card_piFinset]
  simp only [apply_ite card, card_powersetCard, card_univ, Fintype.card_fin, prod_ite]
  have h : (univ.filter fun i ↦ i ∉ S) = Sᶜ := by ext; simp
  simp [h, card_compl]

-- Exact probability of this cylinder under the uniform distribution on neighborhood tables.
private theorem trapped_ratio {d : ℕ} (hd : d ≤ m) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    ((trapped d S T).card : ℚ) / (tables n m d).card =
      ((T.card.choose d : ℚ) / m.choose d) ^ S.card := by
  have hS : S.card ≤ n := by simpa using S.card_le_univ
  have hp : (m.choose d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  have hpow : (m.choose d : ℚ) ^ n =
      (m.choose d : ℚ) ^ (n - S.card) * (m.choose d : ℚ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hS]
  rw [card_tables, card_trapped, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hpow,
    div_pow]
  field_simp

private def failures (n m d k : ℕ) (b : ℕ → ℕ) :=
  (Icc 1 k).biUnion fun j ↦ ((univ : Finset (Fin n)).powersetCard j).biUnion fun S ↦
    ((univ : Finset (Fin m)).powersetCard (b j)).biUnion fun T ↦ trapped d S T

private theorem failure_ratio {d k : ℕ} (hd : d ≤ m) (b : ℕ → ℕ) :
    ((failures n m d k b).card : ℚ) / (tables n m d).card ≤
      ∑ j ∈ Icc 1 k, (n.choose j : ℚ) * m.choose (b j) *
        (((b j).choose d : ℚ) / m.choose d) ^ j := by
  let L (j : ℕ) := (univ : Finset (Fin n)).powersetCard j
  let R (j : ℕ) := (univ : Finset (Fin m)).powersetCard (b j)
  have hcard : (failures n m d k b).card ≤
      ∑ j ∈ Icc 1 k, ∑ S ∈ L j, ∑ T ∈ R j, (trapped d S T).card := by
    refine card_biUnion_le.trans (sum_le_sum fun j _ ↦ ?_)
    exact card_biUnion_le.trans (sum_le_sum fun S _ ↦ card_biUnion_le)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)).trans
  push_cast
  simp_rw [sum_div, trapped_ratio hd]
  apply sum_le_sum
  intro j _
  have he (S : Finset (Fin n)) (hs : S ∈ L j) (T : Finset (Fin m)) (ht : T ∈ R j) :
      ((T.card.choose d : ℚ) / m.choose d) ^ S.card = (((b j).choose d : ℚ) / m.choose d) ^ j := by
    rw [(mem_powersetCard.mp hs).2, (mem_powersetCard.mp ht).2]
  simp only [sum_congr rfl fun S hs ↦ sum_congr rfl fun T ht ↦ he S hs T ht]
  simp [L, R, mul_assoc]

/-- **Finite simple-expander criterion.** Let the two sides have sizes $n,m$, and let each
left vertex choose $d\le m$ distinct neighbors. For $1\le j\le k$, prescribe $b(j)\le m$. If
the sum of $\binom nj\binom m{b(j)}(\binom{b(j)}d/\binom md)^j$ over these $j$ is below one,
some choice of the neighborhoods gives more than $b(j)$ neighbors to every left set of size
$j$ throughout that range.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2, Theorem 11.2.3, p. 205, and §11.6, pp. 226–228
(probabilistic existence; here the row samples are taken without replacement). -/
theorem exists_of_sum_choose_lt_one {d k : ℕ} (hd : d ≤ m) (b : ℕ → ℕ)
    (hb : ∀ j ∈ Icc 1 k, b j ≤ m)
    (h : (∑ j ∈ Icc 1 k, (n.choose j : ℚ) * m.choose (b j) *
      (((b j).choose d : ℚ) / m.choose d) ^ j) < 1) :
    ∃ N : Fin n → Finset (Fin m), (∀ i, (N i).card = d) ∧
      ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k → b S.card < (S.biUnion N).card := by
  have hp : (0 : ℚ) < (tables n m d).card := by
    rw [card_tables]; exact_mod_cast pow_pos (Nat.choose_pos hd) n
  have hlt := (div_lt_iff₀ hp).mp ((failure_ratio (n := n) hd b).trans_lt h)
  rw [one_mul] at hlt
  obtain ⟨N, hN, hgood⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hlt)
  have hrow (i : Fin n) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hN i)
  refine ⟨N, fun i ↦ (hrow i).2, fun S hs hk ↦ ?_⟩
  by_contra! hsmall
  have hj : S.card ∈ Icc 1 k := mem_Icc.mpr ⟨hs.card_pos, hk⟩
  obtain ⟨T, hsub, hT⟩ := exists_superset_card_eq hsmall (by simpa using hb S.card hj)
  apply hgood
  refine mem_biUnion.mpr ⟨S.card, hj, mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨subset_univ _, hT⟩, Fintype.mem_piFinset.mpr ?_⟩⟩⟩
  intro i
  by_cases hi : i ∈ S
  · simpa [hi] using mem_powersetCard.mpr ⟨(biUnion_subset_iff_forall_subset.mp hsub) i hi,
      (hrow i).2⟩
  · simpa [hi] using mem_powersetCard.mpr (hrow i)

private theorem geom_half (k : ℕ) : (∑ j ∈ Icc 1 k, (1 / 2 : ℚ) ^ j) = 1 - (1 / 2 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, pow_succ]; ring

/-- **Geometric expansion criterion.** Given $n$ left and $m>0$ right vertices, let $d\le m$
be the number of distinct neighbors assigned to each left vertex. Take integer $r\ge1$ and
cutoff $k$ with $rk\le m$. If $nm^r\binom{\max\{rk-1,0\}}d/\binom md\le1/2$, there is an
assignment in which every left set $S$ of at most $k$ vertices has at least $r|S|$ distinct
neighbors.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §11.2.1, Theorem 11.2.3, p. 205, and §11.6, pp. 226–228, use a
probabilistic existence argument with replacement. The closed integer cutoff and the sufficient
one-half criterion for distinct neighbors are derived here. -/
theorem exists_of_geometric_bound {d k r : ℕ} (hd : d ≤ m) (hm : 0 < m) (hr : 0 < r)
    (hk : r * k ≤ m)
    (h : (n : ℚ) * (m : ℚ) ^ r * (((r * k - 1).choose d : ℚ) / m.choose d) ≤ 1 / 2) :
    ∃ N : Fin n → Finset (Fin m), (∀ i, (N i).card = d) ∧
      ∀ S : Finset (Fin n), S.card ≤ k → r * S.card ≤ (S.biUnion N).card := by
  let b (j : ℕ) := r * j - 1
  have hb (j : ℕ) (hj : j ∈ Icc 1 k) : b j ≤ m :=
    (Nat.sub_le ..).trans ((Nat.mul_le_mul_left r (mem_Icc.mp hj).2).trans hk)
  apply (exists_of_sum_choose_lt_one hd b hb ?_).imp
  · rintro N ⟨hN, hS⟩
    refine ⟨hN, fun S hSk ↦ ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    · have hlt := hS S hs hSk
      have hpos := Nat.mul_pos hr hs.card_pos
      dsimp [b] at hlt
      omega
  have hterm (j : ℕ) (hj : j ∈ Icc 1 k) :
      (n.choose j : ℚ) * m.choose (b j) * (((b j).choose d : ℚ) / m.choose d) ^ j ≤
        (1 / 2 : ℚ) ^ j := by
    have ha : (n.choose j : ℚ) ≤ (n : ℚ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
    have hB : (m.choose (b j) : ℚ) ≤ ((m : ℚ) ^ r) ^ j := by
      rw [← pow_mul]
      exact_mod_cast (Nat.choose_le_pow m (b j)).trans (Nat.pow_le_pow_right hm (Nat.sub_le ..))
    have hratio : ((b j).choose d : ℚ) / m.choose d ≤ ((r * k - 1).choose d : ℚ) / m.choose d := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Nat.choose_le_choose d (Nat.sub_le_sub_right
        (Nat.mul_le_mul_left r (mem_Icc.mp hj).2) 1)
    calc _ ≤ (n : ℚ) ^ j * ((m : ℚ) ^ r) ^ j * (((r * k - 1).choose d : ℚ) / m.choose d) ^ j := by
           gcongr
         _ ≤ _ := by
           rw [← mul_pow, ← mul_pow]
           exact pow_le_pow_left₀ (by positivity) h j
  exact (sum_le_sum hterm).trans_lt (by
    rw [geom_half]
    linarith [pow_pos (by norm_num : (0 : ℚ) < 1 / 2) k])

end MathlibExt.Combinatorics.Coding.RandomBipartiteExpansion
