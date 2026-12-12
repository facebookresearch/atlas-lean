/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.BoundedSubsetSums
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Bounds and computations for bounded subset sums

When only subsets of size one or two are allowed, the sumset is the union of the input set
and the sums of distinct pairs. For sets of $k \ge 2$ positive integers, or nonnegative
integers containing zero, with $1 \le \alpha$ and $\alpha + \beta + 1 \le k$, padding with
zeros gives sharp bounds via the Yang–Chen theorem. In the mixed-sign bound, under
`1 ≤ α < n + p - β < n ≤ p`, the upper cutoff `n + p - β` is smaller than both sign counts,
and the bound subtracts a triangular correction for each sign.

## References

* Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
  (2024), Article A116, pp. 1–35, Theorem 6 (pp. 6–7), using Lemmas 1–2 (p. 5), and
  Theorem 7, Case I (the two cutoff corrections).
* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*,
  European Journal of Combinatorics 47 (2015), pp. 103–114, Section 2.
* H. K. Dwivedi and R. K. Mistri, *Direct and inverse problems for subset sums with certain
  restrictions*, INTEGERS 22 (2022), Article A112, for the padding approach cited by Mistri.
-/

set_option autoImplicit false

namespace MetaMathlibExt

open Finset

/-- **Bounded sums of one or two elements.** For a finite set in an additive commutative monoid,
if subtracting `β` from the cardinality leaves `2`, the subset sums with lower bound `1` are
exactly the elements of the set and the sums of two distinct elements. -/
public theorem boundedSubsetSums_one_eq_union_offDiag {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (A : Finset G) (β : ℕ) (h : A.card - β = 2) :
    boundedSubsetSums 1 β A = A ∪ A.offDiag.image (fun ab => ab.1 + ab.2) := by
  ext x
  simp only [boundedSubsetSums, h, mem_biUnion, mem_Icc, restrictedSumset, mem_image,
    mem_powersetCard, mem_union, mem_offDiag]
  constructor
  · rintro ⟨m, hm, B, ⟨hBA, hcard⟩, rfl⟩
    rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
    · obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
      exact Or.inl (by simpa using hBA (mem_singleton_self a))
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
      exact Or.inr ⟨(a, b), ⟨hBA (by simp), hBA (by simp), hab⟩, by simp [hab]⟩
  · rintro (hx | ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩)
    · exact ⟨1, by decide, {x}, ⟨by simpa using hx, by simp⟩, by simp⟩
    · exact ⟨2, by decide, {a, b}, ⟨by simp [insert_subset, ha, hb],
        card_eq_two.mpr ⟨a, b, hab, rfl⟩⟩, by simp [hab]⟩

/-- **Mixed-sign bound with two upper-cutoff corrections.** For natural numbers satisfying
`1 ≤ α < n + p - β < n ≤ p`, the mixed-sign bound is `T(p) + T(n) + 1` minus the two
penalties `T(β - n)` and `T(β - p)`, where `T(x) = x(x+1)/2` over the integers. -/
public theorem mixedSignSubsetSumBound_eq_of_cutoff_lt (n p α β : ℕ) (hα : 1 ≤ α)
    (hαh : α < n + p - β) (hhn : n + p - β < n) (hnp : n ≤ p) :
    let T (x : ℤ) := x * (x + 1) / 2
    mixedSignSubsetSumBound n p α β = T p + T n + 1 - T ((β : ℤ) - n) - T ((β : ℤ) - p) := by
  have h : (1 : ℤ) ≤ α ∧ (α : ℤ) < (n : ℤ) + p - β ∧ (n : ℤ) + p - β < n ∧
      (n : ℤ) ≤ p := by
    omega
  simp [mixedSignSubsetSumBound, h]

/-- **Sharp bound with one repeated zero and a unit-capacity tail.** With capacity `h - a`
at index zero and one at each of the `k` other indices, every strictly increasing integer
tuple satisfies the displayed lower bound. The consecutive index tuple attains it.

Source: R. K. Mistri, [*Subset and Subsequence Sums with Bounded Numbers of Terms*, Theorem 6, pp. 6–7](https://math.colgate.edu/~integers/y116/y116.pdf#page=6),
using the Yang–Chen bound with these capacities. -/
public theorem padded_yangChen_bound (k a h : ℕ) (hah : a < h) (hak : a < k) :
    let r : Fin (k + 1) → ℕ := Fin.cons (h - a) (fun _ => 1)
    let L : ℤ := ((k + 1).choose 2 : ℤ) - (a + 1).choose 2 - (k - h + 1).choose 2 + 1
    (∀ b : Fin (k + 1) → ℤ, StrictMono b → L ≤ (generalizedHFoldSumset b r h).card) ∧
    ((generalizedHFoldSumset (fun i => (i.val : ℤ)) r h).card : ℤ) = L := by
  dsimp only
  rw [← yangChenBound_cons_sub_one k a h hah hak]
  apply yangChen_card_generalizedHFoldSumset_ge_and_eq_indices
  · intro i
    exact Fin.cases (by simpa using Nat.sub_pos_of_lt hah) (fun _ => by simp) i
  · omega
  · simp [Fin.sum_univ_succ]
    omega

private theorem image_indices_add_eq_Icc (k : ℕ) (c : ℤ) :
    univ.image (fun i : Fin k => (i.val : ℤ) + c) = Icc c (c + k - 1) := by
  ext x
  simp only [mem_Icc, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    omega
  · intro hx
    refine ⟨⟨(x - c).toNat, by omega⟩, ?_⟩
    simp only
    omega

-- The tail of the consecutive tuple (starting at zero) starts at one.
private theorem cons_zero_indices (k : ℕ) :
    Fin.cons 0 (fun i : Fin k => (i.val : ℤ) + 1) = (fun i => (i.val : ℤ)) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp [Fin.val_succ]) i

/-- **Sharp lower bounds for bounded subset sums of nonnegative sets.** Let $k$, $\alpha$, $\beta$
be natural numbers with $k \ge 2$, $\alpha \ge 1$ and $\alpha + \beta + 1 \le k$. For a finite set
$A$ of integers write $\Sigma_\alpha^\beta(A)$ for the set of sums of subsets $B \subseteq A$ with
$\alpha \le |B| \le |A| - \beta$. Every set $A$ of $k$ positive integers satisfies
$|\Sigma_\alpha^\beta(A)| \ge \binom{k+1}{2} - \binom{\alpha+1}{2} - \binom{\beta+1}{2} + 1$,
and every set $A$ of $k$ nonnegative integers containing $0$ satisfies
$|\Sigma_\alpha^\beta(A)| \ge \binom{k}{2} - \binom{\alpha}{2} - \binom{\beta}{2} + 1$. Both
bounds are attained: the first by $A = \{1, 2, \dots, k\}$ and the second by
$A = \{0, 1, \dots, k - 1\}$.

Source: Raj Kumar Mistri, *Subset and Subsequence Sums with Bounded Numbers of Terms*, INTEGERS 24
(2024), Article A116, Theorem 6 (`integers-2024-A116-thm-6`). -/
public theorem card_boundedSubsetSums_ge_of_nonneg (k α β : ℕ) (hk : 2 ≤ k)
    (hα : 1 ≤ α) (hαβ : α + β + 1 ≤ k) :
    (∀ A : Finset ℤ, A.card = k → (∀ x ∈ A, 0 < x) →
      ((k + 1).choose 2 : ℤ) - (α + 1).choose 2 - (β + 1).choose 2 + 1 ≤
        (boundedSubsetSums α β A).card) ∧
    (∀ A : Finset ℤ, A.card = k → (∀ x ∈ A, 0 ≤ x) → 0 ∈ A →
      (k.choose 2 : ℤ) - α.choose 2 - β.choose 2 + 1 ≤ (boundedSubsetSums α β A).card) ∧
    ((boundedSubsetSums α β (Finset.Icc 1 (k : ℤ))).card : ℤ) =
      ((k + 1).choose 2 : ℤ) - (α + 1).choose 2 - (β + 1).choose 2 + 1 ∧
    ((boundedSubsetSums α β (Finset.Icc 0 ((k : ℤ) - 1))).card : ℤ) =
      (k.choose 2 : ℤ) - α.choose 2 - β.choose 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨posLower, posEq⟩ := padded_yangChen_bound (m + 1) α (m + 1 - β) (by omega) (by omega)
  obtain ⟨zeroLower, zeroEq⟩ :=
    padded_yangChen_bound m (α - 1) (m + 1 - β) (by omega) (by omega)
  have hposCap : m + 1 - β - α = m + 1 - α - β := by omega
  have hposTail : m + 1 - (m + 1 - β) = β := by omega
  have hzeroCap : m + 1 - β - (α - 1) = m + 1 - α - β + 1 := by omega
  have hαpred : α - 1 + 1 = α := by omega
  have hzeroTail : (m - (m + 1 - β) + 1).choose 2 = β.choose 2 := by
    by_cases hβ : β = 0
    · rw [hβ, show m - (m + 1 - 0) + 1 = 1 by omega]
      decide
    · rw [show m - (m + 1 - β) + 1 = β by omega]
  rw [hposCap, hposTail] at posLower posEq
  rw [hzeroCap, hαpred, hzeroTail] at zeroLower zeroEq
  have paddingPos (b : Fin (m + 1) → ℤ) (hb : StrictMono b) (hp : ∀ i, 0 < b i) :=
    boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_not_mem b hb.injective
      (fun i => (hp i).ne') α β hαβ
  have paddingZero (b : Fin m → ℤ) (hb : StrictMono b) (hp : ∀ i, 0 < b i) :=
    boundedSubsetSums_eq_generalizedHFoldSumset_of_zero_mem b hb.injective
      (fun i => (hp i).ne') α β hα (by omega) (by omega)
  have hmono (t : ℕ) : StrictMono (fun i : Fin t => (i.val : ℤ) + 1) := by
    intro i j hij
    have hij' : (i.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hij
    change (i.val : ℤ) + 1 < (j.val : ℤ) + 1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A hA hp
    let b := A.orderEmbOfFin hA
    have hbpos (i : Fin (m + 1)) : 0 < b i := hp _ (A.orderEmbOfFin_mem hA i)
    rw [← A.image_orderEmbOfFin_univ hA, paddingPos b b.strictMono hbpos]
    exact posLower _ (Fin.strictMono_cons.mpr ⟨hbpos, b.strictMono⟩)
  · intro A hA hp h0
    have hcard : (A.erase 0).card = m := by rw [card_erase_of_mem h0, hA]; omega
    let b := (A.erase 0).orderEmbOfFin hcard
    have hbpos (i : Fin m) : 0 < b i := by
      have hi := mem_erase.mp ((A.erase 0).orderEmbOfFin_mem hcard i)
      exact lt_of_le_of_ne (hp _ hi.2) hi.1.symm
    have hA' : univ.image (Fin.cons 0 b) = A := by
      apply Finset.coe_injective
      simp [b, Finset.coe_image, h0]
    rw [← hA', paddingZero b b.strictMono hbpos]
    exact zeroLower _ (Fin.strictMono_cons.mpr ⟨hbpos, b.strictMono⟩)
  · let b (i : Fin (m + 1)) : ℤ := (i.val : ℤ) + 1
    have hbpos (i : Fin (m + 1)) : 0 < b i := by simp [b]
    have hI : univ.image b = Icc 1 ((m + 1 : ℕ) : ℤ) := by
      simpa [b] using image_indices_add_eq_Icc (m + 1) 1
    rw [← hI, paddingPos b (hmono _) hbpos, cons_zero_indices]
    exact posEq
  · let b (i : Fin m) : ℤ := (i.val : ℤ) + 1
    have hbpos (i : Fin m) : 0 < b i := by simp [b]
    have hI : univ.image (Fin.cons 0 b) = Icc 0 (((m + 1 : ℕ) : ℤ) - 1) := by
      rw [cons_zero_indices]
      simpa using image_indices_add_eq_Icc (m + 1) 0
    rw [← hI, paddingZero b (hmono _) hbpos, cons_zero_indices]
    exact zeroEq

end MetaMathlibExt
