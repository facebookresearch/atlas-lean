/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
import MathlibExt.Combinatorics.Additive.BoundedSubsetSumsComputations
import MathlibExt.Combinatorics.Additive.YangChen
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic.LinearCombination

/-!
# Equality in the bounded subset-sum estimate for nonnegative integers

Pad a subset by copies of zero. At equality, two feasible coefficient tuples with the same
index sum have the same weighted sum: otherwise the increasing paths below one and above
the other would contain too many distinct sums. Moving two tokens across two disjoint
adjacent pairs then equates their gaps, including the gap from zero to the smallest positive
entry. Four coordinates give the exceptional relation; with five or more all gaps coincide.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*,
INTEGERS 24 (2024), A116, Theorem 9, pp. 15–17,
<https://math.colgate.edu/~integers/y116/y116.pdf#page=15>.
-/

namespace MetaMathlibExt
namespace BoundedSumRigidity
open Finset YangChen
open scoped Pointwise

private abbrev idx {n : ℕ} (i : Fin n) : ℤ := i.val

private def cap (n c : ℕ) : Fin (n + 1) → ℕ := Fin.cons c (fun _ => 1)

-- Disjoint adjacent pairs have equal gaps. When there are four gaps, the
-- second gap can be compared with the first through the fourth.
private lemma rigidity {n h c : ℕ} (a : Fin (n + 1) → ℤ) (ha : StrictMono a) (a0 : a 0 = 0)
    (hc : 0 < c) (hh : 2 ≤ h) (ht : h + 2 ≤ n + c)
    (eqn : (generalizedHFoldSumset a (cap n c) h).card =
      (generalizedHFoldSumset idx (cap n c) h).card) :
    (4 ≤ n → ∃ d : ℤ, 0 < d ∧ ∀ i, a i = i.val * d) ∧
    (∀ (three : n = 3), a ⟨3, by omega⟩ = a ⟨1, by omega⟩ + a ⟨2, by omega⟩) := by
  have gaps (i j : ℕ) (sep : i + 1 < j) (jn : j < n) :
      a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩ = a ⟨j + 1, by omega⟩ - a ⟨j, by omega⟩ := by
    apply disjoint_gaps_of_min_card a ha (cap n c)
      (fun x => Fin.cases (by simpa [cap] using hc) (fun _ => by simp [cap]) x)
      hh (by simpa [cap, Fin.sum_univ_succ, add_comm] using ht) eqn _ _ _ _ rfl sep rfl
  constructor
  · intro big; let d := a ⟨1, by omega⟩ - a 0
    have lt : (0 : Fin (n + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
    have pos : 0 < d := sub_pos.mpr (ha lt)
    refine ⟨d, pos, ?_⟩
    have step (i : ℕ) (lt : i < n) : a ⟨i + 1, by omega⟩ - a ⟨i, by omega⟩ = d := by
      by_cases z : i = 0
      · subst i; rfl
      by_cases o : i = 1
      · subst i; exact (gaps 1 3 (by omega) big).trans (gaps 0 3 (by omega) big).symm
      · exact (gaps 0 i (by omega) lt).symm
    intro i; obtain ⟨i, hi⟩ := i
    induction i with
    | zero => simpa using a0
    | succ i ih =>
      have prev := ih (by omega)
      have st := step i (by omega)
      push_cast; linear_combination prev + st
  · rintro rfl; have g := gaps 0 2 (by decide) (by decide); change a 1 - a 0 = a 3 - a 2 at g
    change a 3 = a 1 + a 2
    omega

private lemma classify_tail {n h c : ℕ} (b : Fin n → ℤ) (hm : StrictMono b) (pos : ∀ i, 0 < b i)
    (hc : 0 < c) (hh : 2 ≤ h) (ht : h + 2 ≤ n + c)
    (eqn : (generalizedHFoldSumset (Fin.cons 0 b) (cap n c) h).card =
      (generalizedHFoldSumset idx (cap n c) h).card) :
    (4 ≤ n → ∃ d : ℤ, 0 < d ∧ univ.image b = d • Icc 1 (n : ℤ)) ∧
    (n = 3 → ∃ x y : ℤ, 0 < x ∧ x < y ∧ univ.image b = {x, y, x + y}) := by
  obtain ⟨scale, three⟩ := rigidity (Fin.cons 0 b) (Fin.strictMono_cons.mpr ⟨pos, hm⟩)
    (Fin.cons_zero ..) hc hh ht eqn
  constructor
  · intro big; obtain ⟨d, hd, term⟩ := scale big
    have each (i : Fin n) : b i = ((i.val : ℤ) + 1) * d := by
      simpa only [Fin.cons_succ, Fin.val_succ, Nat.cast_add, Nat.cast_one] using term i.succ
    refine ⟨d, hd, ?_⟩; rw [smul_finset_def]; ext x
    simp only [mem_image, mem_univ, true_and, mem_Icc, smul_eq_mul]
    constructor
    · rintro ⟨i, rfl⟩; refine ⟨(i.val : ℤ) + 1, ⟨by omega, by have := i.isLt; omega⟩, ?_⟩
      rw [each, mul_comm]
    · rintro ⟨v, ⟨lo, hi⟩, rfl⟩; let i : Fin n := ⟨(v - 1).toNat, by omega⟩
      exact ⟨i, by rw [each, mul_comm]; congr 1; dsimp [i]; omega⟩
  · rintro rfl
    have sum : b 2 = b 0 + b 1 := three rfl
    refine ⟨b 0, b 1, pos _, hm (by decide), ?_⟩
    ext x; simp [Fin.exists_fin_succ, sum, eq_comm]

private lemma two_entries (b : Fin 2 → ℤ) (hm : StrictMono b) (pos : ∀ i, 0 < b i) :
    ∃ x y : ℤ, 0 < x ∧ x < y ∧ insert 0 (univ.image b) = {0, x, y} := by
  refine ⟨b 0, b 1, pos _, hm (by decide), ?_⟩; ext x; simp [Fin.exists_fin_succ, eq_comm]

private lemma add_zero_interval {n : ℕ} (d : ℤ) :
    insert 0 (d • Icc 1 (n : ℤ)) = d • Icc 0 (n : ℤ) := by
  have eqn : insert 0 (Icc 1 (n : ℤ)) = Icc 0 (n : ℤ) := by ext x; simp; omega
  rw [← eqn, smul_finset_def, smul_finset_def, image_insert]; simp

end BoundedSumRigidity

open Finset BoundedSumRigidity YangChen
open scoped Pointwise

/-- **Inverse theorem for subset sums of nonnegative sets.** Let $k \ge 3$ and let $\alpha, \beta$
be natural numbers with $1 \le \alpha \le k - 2$, $\beta \le k - 2$ and $\alpha + \beta \le k - 1$.
Let $A$ be a set of $k$ integers, and let $\Sigma^{\beta}_{\alpha}(A)$ be the set of sums of
subsets $B \subseteq A$ with $\alpha \le |B| \le k - \beta$. If all elements of $A$ are positive
and $|\Sigma^{\beta}_{\alpha}(A)| = \binom{k+1}{2} - \binom{\alpha+1}{2} - \binom{\beta+1}{2} + 1$,
then $A = d \cdot \{1, 2, \dots, k\}$ for some integer $d > 0$ when $k \ne 3$, and
$A = \{x, y, x + y\}$ for some integers $0 < x < y$ when $k = 3$. If all elements of $A$ are
nonnegative, $0 \in A$ and
$|\Sigma^{\beta}_{\alpha}(A)| = \binom{k}{2} - \binom{\alpha}{2} - \binom{\beta}{2} + 1$, then
$A = d \cdot \{0, 1, \dots, k - 1\}$ for some integer $d > 0$ when $k \ge 5$,
$A = \{0, x, y\}$ for some integers $0 < x < y$ when $k = 3$, and
$A = \{0, x, y, x + y\}$ for some integers $0 < x < y$ when $k = 4$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 9 (`integers-2024-A116-thm-9`). -/
public theorem boundedSubsetSums_inverse_of_nonneg (A : Finset ℤ) (k α β : ℕ)
    (hk : 3 ≤ k) (hA : A.card = k) (hα : 1 ≤ α) (hα2 : α + 2 ≤ k) (hβ : β + 2 ≤ k)
    (hαβ : α + β + 1 ≤ k) :
    ((∀ x ∈ A, 0 < x) → ((boundedSubsetSums α β A).card : ℤ) =
        ((k + 1).choose 2 : ℤ) - (α + 1).choose 2 - (β + 1).choose 2 + 1 →
      (k ≠ 3 → ∃ d : ℤ, 0 < d ∧ A = d • Finset.Icc 1 (k : ℤ)) ∧
      (k = 3 → ∃ x y : ℤ, 0 < x ∧ x < y ∧ A = {x, y, x + y})) ∧
    ((∀ x ∈ A, 0 ≤ x) → 0 ∈ A → ((boundedSubsetSums α β A).card : ℤ) =
        (k.choose 2 : ℤ) - α.choose 2 - β.choose 2 + 1 →
      (5 ≤ k → ∃ d : ℤ, 0 < d ∧ A = d • Finset.Icc 0 ((k : ℤ) - 1)) ∧
      (k = 3 → ∃ x y : ℤ, 0 < x ∧ x < y ∧ A = {0, x, y}) ∧
      (k = 4 → ∃ x y : ℤ, 0 < x ∧ x < y ∧ A = {0, x, y, x + y})) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  constructor
  · intro pos card
    let b := A.orderEmbOfFin hA
    have hp (i : Fin (m + 1)) : 0 < b i := pos _ (A.orderEmbOfFin_mem hA i)
    have cls := classify_tail b b.strictMono hp (c := m + 1 - α - β) (h := m + 1 - β) (by omega)
      (by omega) (by omega) (by
        have pad := boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_not_mem b b.injective
          (fun i => (hp i).ne') α β hαβ
        rw [show univ.image b = A from A.image_orderEmbOfFin_univ hA] at pad
        have val := (padded_yangChen_bound (m + 1) α (m + 1 - β) (by omega) (by omega)).2
        rw [show m + 1 - β - α = m + 1 - α - β by omega] at val
        rw [show m + 1 - (m + 1 - β) + 1 = β + 1 by omega] at val
        exact_mod_cast (pad ▸ card).trans val.symm)
    rw [show univ.image b = A from A.image_orderEmbOfFin_univ hA] at cls
    exact ⟨fun ne => cls.1 (by omega), cls.2⟩
  · intro nonneg zero card
    have sz : (A.erase 0).card = m := by rw [card_erase_of_mem zero, hA]; omega
    let b := (A.erase 0).orderEmbOfFin sz
    have hp (i : Fin m) : 0 < b i := by
      obtain ⟨ne, mem⟩ := mem_erase.mp ((A.erase 0).orderEmbOfFin_mem sz i)
      exact lt_of_le_of_ne (nonneg _ mem) ne.symm
    have orig : insert 0 (univ.image b) = A := by rw [show univ.image b = A.erase 0 from
      (A.erase 0).image_orderEmbOfFin_univ sz, insert_erase zero]
    have inp : univ.image (Fin.cons 0 b) = A := by
      rw [← orig]; ext x; simp [Fin.exists_fin_succ, eq_comm]
    have cls := classify_tail b b.strictMono hp (c := m + 1 - α - β + 1) (h := m + 1 - β) (by omega)
      (by omega) (by omega) (by
        have pad := boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_mem b b.injective
          (fun i => (hp i).ne') α β hα (by omega) (by omega)
        rw [inp] at pad
        have val := (padded_yangChen_bound m (α - 1) (m + 1 - β) (by omega) (by omega)).2
        rw [show m + 1 - β - (α - 1) = m + 1 - α - β + 1 by omega] at val
        have cut : (m - (m + 1 - β) + 1).choose 2 = β.choose 2 := by
          by_cases z : β = 0
          · subst β; rw [show m - (m + 1 - 0) + 1 = 1 by omega]; decide
          · congr 1; omega
        rw [show α - 1 + 1 = α by omega, cut] at val
        exact_mod_cast (pad ▸ card).trans val.symm)
    refine ⟨?_, ?_, ?_⟩
    · intro big; obtain ⟨d, hd, scale⟩ := cls.1 (by omega)
      exact ⟨d, hd, by rw [← orig, scale, add_zero_interval]; simp⟩
    · intro small; obtain rfl : m = 2 := by omega
      rw [← orig]; exact two_entries b b.strictMono hp
    · intro small; obtain ⟨x, y, hx, hy, sum⟩ := cls.2 (by omega)
      exact ⟨x, y, hx, hy, by rw [← orig, sum]⟩

end MetaMathlibExt
