/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic Fejér interpolation on a simplex -/

public section
namespace SimplexInterpolation
open Finset
namespace Quadratic
variable {ι : Type*} [LinearOrder ι]

-- Sum over increasing tuples, adding the final index last.
private def ord (s : Finset ι) (f : Finset ι → ι → ℝ) := ∑ j ∈ s, f (s.filter (· < j)) j
private lemma append (s : Finset ι) (a : ι) (ha : ∀ i ∈ s, i < a) (f : Finset ι → ι → ℝ) :
    ord (insert a s) f = ord s f + f s a := by
  classical
  have na : a ∉ s := fun h ↦ (ha a h).false
  rw [ord, sum_insert na]; rw [show (insert a s).filter (· < a) = s by
    ext i; simp only [mem_filter, mem_insert]; constructor
    · rintro ⟨rfl | h, lt⟩
      · exact (lt_irrefl _ lt).elim
      · exact h
    · intro h; exact ⟨Or.inr h, ha _ h⟩]
  rw [add_comm]; congr 1; apply sum_congr rfl; intro j hj
  have e : (insert a s).filter (· < j) = s.filter (· < j) := by
    ext i; simp only [mem_filter, mem_insert]; constructor
    · rintro ⟨rfl | h, lt⟩
      · exact (not_lt_of_gt (ha _ hj) lt).elim
      · exact ⟨h, lt⟩
    · rintro ⟨h, lt⟩; exact ⟨Or.inr h, lt⟩
  rw [e]

private def two (s : Finset ι) (f : ι → ι → ℝ) := ord s (fun t j ↦ ∑ i ∈ t, f i j)
private def three (s : Finset ι) (f : ι → ι → ι → ℝ) := ord s (fun t k ↦ two t (fun i j ↦ f i j k))
private def four (s : Finset ι) (f : ι → ι → ι → ι → ℝ) :=
  ord s (fun t l ↦ three t (fun i j k ↦ f i j k l))
private lemma two_add (s : Finset ι) (f g : ι → ι → ℝ) :
    two s (fun i j ↦ f i j + g i j) = two s f + two s g := by simp [two, ord, sum_add_distrib]
private lemma two_mul_const (s : Finset ι) (f : ι → ι → ℝ) (v : ℝ) :
    two s (fun i j ↦ f i j * v) = two s f * v := by simp [two, ord, sum_mul]
private lemma three_mul_const (s : Finset ι) (f : ι → ι → ι → ℝ) (v : ℝ) :
    three s (fun i j k ↦ f i j k * v) = three s f * v := by
  simp [three, ord, two_mul_const, sum_mul]

private def pwr (s : Finset ι) (x : ι → ℝ) (n : ℕ) := ∑ i ∈ s, x i ^ n
private def pair (s : Finset ι) (x : ι → ℝ) := two s (fun i j ↦ x i * x j)
private def mixed (s : Finset ι) (x : ι → ℝ) := two s (fun i j ↦ x i * x j * (x i + x j))
private def triple (s : Finset ι) (x : ι → ℝ) := three s (fun i j k ↦ x i * x j * x k)
private def mix4 (s : Finset ι) (x : ι → ℝ) :=
  three s (fun i j k ↦ x i * x j * x k * (x i + x j + x k))
private def quadruple (s : Finset ι) (x : ι → ℝ) := four s (fun i j k l ↦ x i * x j * x k * x l)
private def diff4 (s : Finset ι) (x : ι → ℝ) := two s (fun i j ↦ x i * x j * (x i - x j) ^ 2)
private def pair4 (s : Finset ι) (x : ι → ℝ) := two s (fun i j ↦ (x i * x j) ^ 2)

private lemma rec_pwr (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) (n : ℕ) :
    pwr (insert a s) x n = pwr s x n + x a ^ n := by
  rw [pwr, sum_insert (fun h ↦ (ha a h).false), add_comm]; rfl
private lemma rec_pair (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    pair (insert a s) x = pair s x + pwr s x 1 * x a := by
  unfold pair two; rw [append _ _ ha]; simp [pwr, sum_mul]
private lemma rec_mixed (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    mixed (insert a s) x = mixed s x + (pwr s x 2 * x a + pwr s x 1 * x a ^ 2) := by
  unfold mixed two; rw [append _ _ ha]; congr 1; simp only [pwr, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl; intro i _; ring
private lemma rec_triple (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    triple (insert a s) x = triple s x + pair s x * x a := by
  unfold triple three; rw [append _ _ ha]; congr 1; exact two_mul_const ..
private lemma rec_quad (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    quadruple (insert a s) x = quadruple s x + triple s x * x a := by
  unfold quadruple four; rw [append _ _ ha]; congr 1; exact three_mul_const ..
private lemma rec_mix4 (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    mix4 (insert a s) x = mix4 s x + (mixed s x * x a + pair s x * x a ^ 2) := by
  unfold mix4 three; rw [append _ _ ha]; congr 1; unfold mixed pair
  rw [← two_mul_const, ← two_mul_const, ← two_add]; congr 1; funext i j; ring
private lemma rec_diff4 (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    diff4 (insert a s) x = diff4 s x +
      (pwr s x 3 * x a - 2 * pwr s x 2 * x a ^ 2 + pwr s x 1 * x a ^ 3) := by
  unfold diff4 two; rw [append _ _ ha]; congr 1
  simp only [pwr, mul_assoc, sum_mul, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl; intro i _; ring
private lemma rec_pair4 (s : Finset ι) (x : ι → ℝ) {a : ι} (ha : ∀ i ∈ s, i < a) :
    pair4 (insert a s) x = pair4 s x + pwr s x 2 * x a ^ 2 := by
  unfold pair4 two; rw [append _ _ ha]; congr 1; simp [pwr, sum_mul, mul_pow]

private lemma lower_moments (s : Finset ι) (x : ι → ℝ) :
    pwr s x 1 ^ 2 = pwr s x 2 + 2 * pair s x ∧
    pwr s x 1 * pwr s x 2 = pwr s x 3 + mixed s x ∧
    pwr s x 1 ^ 3 = pwr s x 3 + 3 * mixed s x + 6 * triple s x := by
  induction s using Finset.induction_on_max with
  | empty => simp [pwr, pair, mixed, triple, three, two, ord]
  | insert a s ha ih =>
    simp only [rec_pwr _ _ ha, rec_pair _ _ ha, rec_mixed _ _ ha, rec_triple _ _ ha, pow_one]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ih.1
    · linear_combination ih.2.1
    · linear_combination ih.2.2 + 3 * x a * ih.1

-- Homogenize the cardinal functions with the sum of coordinates before adjoining the final index.
private lemma quartic (s : Finset ι) (x : ι → ℝ) :
    pwr s x 1 ^ 4 + 4 * pwr s x 1 * pwr s x 3 - 4 * pwr s x 4 - pwr s x 1 ^ 2 * pwr s x 2 -
      16 * pair4 s x = 6 * diff4 s x + 10 * mix4 s x + 24 * quadruple s x := by
  induction s using Finset.induction_on_max with
  | empty => simp [pwr, pair4, diff4, mix4, quadruple, two, three, four, ord]
  | insert a s ha ih =>
    have h := lower_moments s x
    simp only [rec_pwr _ _ ha, rec_pair4 _ _ ha, rec_diff4 _ _ ha, rec_mix4 _ _ ha,
      rec_quad _ _ ha, pow_one]
    linear_combination ih + 5 * (x a) ^ 2 * h.1 + 4 * x a * h.2.2 - 2 * x a * h.2.1

private def kernel (s : Finset ι) (x : ι → ℝ) :=
  (∑ i ∈ s, (x i * (2 * x i - 1)) ^ 2) + two s (fun i j ↦ (4 * x i * x j) ^ 2)
private lemma deficit (s : Finset ι) (x : ι → ℝ) (tot : ∑ i ∈ s, x i = 1) :
    1 - kernel s x = 6 * diff4 s x + 10 * mix4 s x + 24 * quadruple s x := by
  have one : pwr s x 1 = 1 := by simpa [pwr] using tot
  have v : (∑ i ∈ s, (x i * (2 * x i - 1)) ^ 2) = 4 * pwr s x 4 - 4 * pwr s x 3 + pwr s x 2 := by
    simp only [pwr, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  have edge : two s (fun i j ↦ (4 * x i * x j) ^ 2) = pair4 s x * 16 := by
    unfold pair4; rw [← two_mul_const]; congr 1; funext i j; ring
  rw [kernel, v, edge, ← quartic, one]; ring

private lemma nonneg_two (s : Finset ι) {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ two s f :=
  sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦ hf i j
private lemma nonneg_three (s : Finset ι) {f : ι → ι → ι → ℝ} (hf : ∀ i j k, 0 ≤ f i j k) :
    0 ≤ three s f := sum_nonneg fun k _ ↦ nonneg_two _ (fun i j ↦ hf i j k)
private lemma term_two (s : Finset ι) {f : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (lt : i < j) : f i j ≤ two s f := by
  apply le_trans (single_le_sum (f := fun t ↦ f t j) (fun t _ ↦ hf t j)
    (mem_filter.mpr ⟨hi, lt⟩ : i ∈ s.filter (· < j)))
  exact single_le_sum (f := fun k ↦ ∑ t ∈ s.filter (· < k), f t k)
    (fun k _ ↦ sum_nonneg (fun t _ ↦ hf t k)) hj
private lemma term_three (s : Finset ι) {f : ι → ι → ι → ℝ} (hf : ∀ i j k, 0 ≤ f i j k)
    {i j k : ι} (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (ij : i < j) (jk : j < k) :
    f i j k ≤ three s f := by
  apply (term_two (s.filter (· < k)) (fun u v ↦ hf u v k) (mem_filter.mpr ⟨hi, ij.trans jk⟩)
    (mem_filter.mpr ⟨hj, jk⟩) ij).trans
  exact single_le_sum (f := fun l ↦ two (s.filter (· < l)) (fun u v ↦ f u v l))
    (fun l _ ↦ nonneg_two _ (fun u v ↦ hf u v l)) hk

private lemma kernel_bound [Fintype ι] (x : ι → ℝ) (nn : ∀ i, 0 ≤ x i) (tot : ∑ i, x i = 1) :
    kernel univ x ≤ 1 ∧ (kernel univ x = 1 →
      (∃ i, ∀ k, x k = if k = i then 1 else 0) ∨
      ∃ i j, i < j ∧ ∀ k, x k = if k = i ∨ k = j then 1 / 2 else 0) := by
  classical
  have nd : 0 ≤ diff4 univ x :=
    nonneg_two _ fun i j ↦ mul_nonneg (mul_nonneg (nn i) (nn j)) (sq_nonneg _)
  let f := fun i j k ↦ x i * x j * x k * (x i + x j + x k)
  have nf (i j k) : 0 ≤ f i j k := mul_nonneg (mul_nonneg (mul_nonneg (nn i) (nn j)) (nn k))
    (add_nonneg (add_nonneg (nn i) (nn j)) (nn k))
  have nt : 0 ≤ mix4 univ x := nonneg_three _ nf
  have nq : 0 ≤ quadruple univ x := sum_nonneg fun l _ ↦ nonneg_three _ fun i j k ↦
    mul_nonneg (mul_nonneg (mul_nonneg (nn i) (nn j)) (nn k)) (nn l)
  have id := deficit univ x tot
  refine ⟨by linarith, fun eq ↦ ?_⟩
  have dz : diff4 univ x = 0 := by linarith
  have tz : three univ f = 0 := by change mix4 univ x = 0; linarith
  let s := univ.filter (fun i ↦ 0 < x i)
  have mem (i : ι) : i ∈ s ↔ 0 < x i := by simp [s]
  have zero (i : ι) (h : i ∉ s) : x i = 0 :=
    (nn i).antisymm' (le_of_not_gt (fun p ↦ h ((mem i).mpr p)))
  have mass : ∑ i ∈ s, x i = 1 := (sum_subset (subset_univ s) (fun i _ h ↦ zero i h)).trans tot
  have small : s.card ≤ 2 := by
    by_contra! gt
    let v := s.orderEmbOfFin (k := s.card) rfl
    let a : Fin s.card := ⟨0, by omega⟩
    let b : Fin s.card := ⟨1, by omega⟩; let c : Fin s.card := ⟨2, gt⟩
    have pos (i : Fin s.card) : 0 < x (v i) := (mem _).mp (orderEmbOfFin_mem ..)
    have h := term_three univ nf (mem_univ (v a)) (mem_univ (v b)) (mem_univ (v c))
      (v.strictMono (show a < b from Nat.zero_lt_one))
      (v.strictMono (show b < c from Nat.lt_succ_self 1))
    have strict : 0 < f (v a) (v b) (v c) := mul_pos (mul_pos (mul_pos (pos a) (pos b)) (pos c))
      (add_pos (add_pos (pos a) (pos b)) (pos c))
    exact strict.not_ge (tz ▸ h)
  have nonempty : s.Nonempty := by by_contra! empty; simp [empty] at mass
  have card : s.card = 1 ∨ s.card = 2 := by have := card_pos.mpr nonempty; omega
  rcases card with e | e
  · obtain ⟨i, hi⟩ := card_eq_one.mp e; left; refine ⟨i, fun k ↦ ?_⟩
    rw [hi, sum_singleton] at mass; split_ifs with h
    · simpa [h] using mass
    · exact zero k (by simp [hi, h])
  · obtain ⟨a, b, ne, hs⟩ := card_eq_two.mp e
    have pair_case (i j : ι) (ij : i < j) (hs : s = {i, j}) :
        ∀ k, x k = if k = i ∨ k = j then 1 / 2 else 0 := by
      have pi := (mem i).mp (by simp [hs]); have pj := (mem j).mp (by simp [hs])
      have le := term_two univ (f := fun i j ↦ x i * x j * (x i - x j) ^ 2)
        (fun u v ↦ mul_nonneg (mul_nonneg (nn u) (nn v)) (sq_nonneg _)) (mem_univ i) (mem_univ j) ij
      have dif : x i = x j := by
        by_contra neq; have h := mul_pos (mul_pos pi pj) (sq_pos_of_ne_zero (sub_ne_zero.mpr neq))
        exact h.not_ge (dz ▸ le)
      rw [hs, sum_insert (by simpa using ij.ne), sum_singleton] at mass
      intro k; split_ifs with h
      · rcases h with rfl | rfl <;> linarith only [dif, mass]
      · exact zero k (by simpa [hs] using h)
    right; rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨a, b, lt, pair_case _ _ lt hs⟩
    · exact ⟨b, a, gt, pair_case _ _ gt (hs.trans (pair_comm ..))⟩

private lemma attain [Fintype ι] (x : ι → ℝ) :
    ((∃ i, ∀ k, x k = if k = i then 1 else 0) ∨
      ∃ i j, i < j ∧ ∀ k, x k = if k = i ∨ k = j then 1 / 2 else 0) → 1 ≤ kernel univ x := by
  classical
  let v (i : ι) := (x i * (2 * x i - 1)) ^ 2; let e (i j : ι) := (4 * x i * x j) ^ 2
  have n1 : 0 ≤ ∑ i, v i := sum_nonneg (fun i _ ↦ sq_nonneg _)
  have n2 : 0 ≤ two univ e := nonneg_two _ (fun i j ↦ sq_nonneg _)
  change _ → 1 ≤ (∑ i, v i) + two univ e
  rintro (⟨i, h⟩ | ⟨i, j, ij, h⟩)
  · have le := single_le_sum (f := v) (fun i _ ↦ sq_nonneg _) (mem_univ i)
    have hv : v i = 1 := by simp [v, h i]; norm_num
    linarith only [le, hv, n2]
  · have le := term_two univ (f := e) (fun i j ↦ sq_nonneg _) (mem_univ i) (mem_univ j) ij
    have he : e i j = 1 := by norm_num [e, h i, h j]
    linarith only [le, he, n1]

end Quadratic

/-- **Quadratic simplex cardinal functions at the interpolation nodes.** Use the pairs $i\le j$
to index the vertices ($i=j$) and the edge midpoints ($i<j$) of the standard $d$-simplex.
The quadratic $\lambda_i(2\lambda_i-1)$ at a vertex index, or $4\lambda_i\lambda_j$ at an edge
index, has value one at its own node and zero at all other nodes.

Source: L. Bos, *On Fekete points for a real simplex*, Indagationes Mathematicae 34 (2023),
274–293, [DOI](https://doi.org/10.1016/j.indag.2022.11.003), read in
[arXiv:2205.06498v1](https://arxiv.org/pdf/2205.06498v1), Definition 0.2, p. 2, and the
cardinal functions in the proof of Proposition 2.1, pp. 6–7. -/
theorem quadratic_cardinal_values (d : ℕ) (i j a b : Fin (d + 1)) (ij : i ≤ j) (ab : a ≤ b) :
    let x := fun k ↦ ((if k = a then (1 : ℝ) else 0) + (if k = b then 1 else 0)) / 2
    (if i = j then x i * (2 * x i - 1) else 4 * x i * x j) = if i = a ∧ j = b then 1 else 0 := by
  dsimp only; split_ifs <;> first | omega | norm_num

open Quadratic in
/-- **Fejér's quadratic simplex property.** Let $\lambda_0,\ldots,\lambda_d$ be nonnegative and
sum to one. The sum of the squares of the quadratic cardinal functions of the vertices and edge
midpoints satisfies
$\sum_i[\lambda_i(2\lambda_i-1)]^2+\sum_{i<j}(4\lambda_i\lambda_j)^2\le1$.
Equality holds exactly at the vertices and edge midpoints.

Source: L. Bos, *On Fekete points for a real simplex*, Indagationes Mathematicae 34 (2023),
274–293, [DOI](https://doi.org/10.1016/j.indag.2022.11.003), read in
[arXiv:2205.06498v1](https://arxiv.org/pdf/2205.06498v1), Definition 0.2, p. 2, and
Proposition 2.1, pp. 6–7, including the deficit identity on p. 7. The equality characterization
and the dimension-zero case are proved here. -/
theorem quadratic_simplex_fejer (d : ℕ) (x : Fin (d + 1) → ℝ) (nn : ∀ i, 0 ≤ x i)
    (tot : ∑ i, x i = 1) :
    let K := (∑ i, (x i * (2 * x i - 1)) ^ 2) + ∑ j, ∑ i ∈ univ.filter (· < j), (4 * x i * x j) ^ 2
    K ≤ 1 ∧ (K = 1 ↔ (∃ i, ∀ k, x k = if k = i then 1 else 0) ∨
      ∃ i j, i < j ∧ ∀ k, x k = if k = i ∨ k = j then 1 / 2 else 0) := by
  have ⟨le, rig⟩ := kernel_bound x nn tot
  exact ⟨le, rig, fun h ↦ le.antisymm (attain x h)⟩

end SimplexInterpolation
