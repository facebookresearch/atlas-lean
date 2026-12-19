/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Tactic

/-!
# Rank dominance under successive and rejective sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle positions. The two weighted
distinct-label designs and their comparison are local.
-/

@[expose] public section

namespace MathlibExt.Probability.SuccessiveDistinctRankDominance

open Finset

/-- **Order factor for sampling the same set by successive weighted draws.**
For $n$ labels with positive weights and an increasing $k$-tuple of their ranks,
sum over the $k!$ draw orders. Each order contributes the product of the reciprocal
remaining weights before its successive draws. Multiplication by the product of the
selected weights then gives the probability of the unordered set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan samples independent uniform oracle locations. This order
factor for weighted draws without repeats is defined here. -/
noncomputable def factor {n k : ℕ} (p : Fin n → ℝ) (s : Fin k → Fin n) : ℝ :=
  ∑ π : Equiv.Perm (Fin k), ∏ i : Fin k,
    ((∑ j, p j) - ∑ j ∈ univ.filter (fun j ↦ j < i), p (s (π j)))⁻¹

/-- **Weights of sorted distinct samples under two designs.**
A tuple not in strictly increasing rank order has weight zero. For a sorted tuple,
use the product of its label weights for independent draws conditioned to be distinct,
up to a common normalization. For successive draws from the remaining labels, also
include the order factor. The weights of the population need not sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan's independent sampling rule does not impose distinctness. The
two weighted designs are defined here. -/
noncomputable def mass {n k : ℕ} (p : Fin n → ℝ) (s : Fin k → Fin n) (successive : Bool) : ℝ := by
  classical
  exact if StrictMono s then (∏ i, p (s i)) * (if successive then factor p s else 1) else 0

private theorem rem_pos {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    (s : Fin k → Fin n) (hs : StrictMono s) (π : Equiv.Perm (Fin k)) (i : Fin k) :
    0 < (∑ j, p j) - ∑ j ∈ univ.filter (fun j ↦ j < i), p (s (π j)) := by
  classical
  let T := univ.filter (fun j ↦ j < i)
  let f := fun j ↦ s (π j)
  have inj : Function.Injective f := hs.injective.comp π.injective
  have miss : f i ∉ T.image f := by
    intro e; obtain ⟨a,ha,eq⟩ := mem_image.mp e
    rw [inj eq] at ha; simp [T] at ha
  apply sub_pos.mpr
  change (∑ j ∈ T, p (f j)) < ∑ j,p j
  rw [← Finset.sum_image (f := p) (s := T) inj.injOn]
  exact sum_lt_sum_of_subset (subset_univ _) (mem_univ _) miss (hp _) (fun j _ _ ↦ (hp j).le)

private theorem factor_nonneg {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j)
    {s : Fin k → Fin n} (hs : StrictMono s) : 0 ≤ factor p s := by
  apply sum_nonneg; intro π _; apply prod_nonneg; intro i _
  exact inv_nonneg.mpr (rem_pos p hp s hs π i).le

private theorem factor_le {n k : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (order : Monotone p)
    {x y : Fin k → Fin n} (hx : StrictMono x) (hy : StrictMono y) (xy : x ≤ y) :
    factor p x ≤ factor p y := by
  apply sum_le_sum; intro π _
  apply prod_le_prod₀ (fun i _ ↦ inv_nonneg.mpr (rem_pos p hp x hx π i).le)
  intro i _; apply inv_anti₀ (rem_pos p hp y hy π i)
  exact sub_le_sub_left (sum_le_sum (fun j _ ↦ order (xy (π j)))) _

/-- **Successive distinct draws favor every increasing statistic of the sorted ranks.**
For $2≤k<n$, sort the $n$ labels by nondecreasing positive weight. Take $k$ successive
weighted draws without replacement, or take $k$ independent weighted draws and condition
on distinct labels. Sort the resulting set in either case. For every nonnegative score
nondecreasing in all $k$ ranks, the mean in the first design is at least the mean in the
second. The comparison below cross-multiplies the two total masses; ties in weight are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Algorithm 2.24, p. 24. Vadhan estimates an average from independent uniform queries. The
comparison of these two distinct-label laws is proved here. -/
theorem dominates {n k : ℕ} (_size : 2 ≤ k) (_fit : k < n) (p : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (order : Monotone p) (g : (Fin k → Fin n) → ℝ)
    (positive : ∀ s, 0 ≤ g s) (inc : Monotone g) :
    (∑ s, mass p s false * g s) * (∑ s : Fin k → Fin n, mass p s true) ≤
      (∑ s : Fin k → Fin n, mass p s false) * ∑ s, mass p s true * g s := by
  classical
  let P := fun s : Fin k → Fin n ↦ ∏ i, p (s i)
  have base (s : Fin k → Fin n) : 0 ≤ P s := prod_nonneg (fun i _ ↦ (hp _).le)
  have nn (s : Fin k → Fin n) (b : Bool) : 0 ≤ mass p s b := by
    by_cases ok : StrictMono s
    · cases b <;> simp only [mass, ite_eq_left ok, Bool.false_eq_true, ite_false, ite_true, mul_one]
      · exact base s
      · exact mul_nonneg (base s) (factor_nonneg p hp ok)
    · simp [mass,ok]
  apply four_functions_theorem_univ (fun s ↦ mass p s false * g s) (fun s ↦ mass p s true)
    (fun s ↦ mass p s false) (fun s ↦ mass p s true * g s)
    (fun s ↦ mul_nonneg (nn s false) (positive s)) (fun s ↦ nn s true) (fun s ↦ nn s false)
    (fun s ↦ mul_nonneg (nn s true) (positive s))
  intro x y
  have rhs := mul_nonneg (nn (x ⊓ y) false) (mul_nonneg (nn (x ⊔ y) true) (positive (x ⊔ y)))
  by_cases hx : StrictMono x
  · by_cases hy : StrictMono y
    · have low : StrictMono (x ⊓ y) := fun _ _ lt ↦ min_lt_min (hx lt) (hy lt)
      have high : StrictMono (x ⊔ y) := fun _ _ lt ↦ max_lt_max (hx lt) (hy lt)
      have balance : P x * P y = P (x ⊓ y) * P (x ⊔ y) := by
        unfold P; rw [← prod_mul_distrib,← prod_mul_distrib]
        apply prod_congr rfl; intro i _; change p (x i)*p (y i) = p (min _ _)*p (max _ _)
        rcases le_total (x i) (y i) with le | le
        · rw [min_eq_left le,max_eq_right le]
        · rw [min_eq_right le,max_eq_left le,mul_comm]
      have fg := mul_le_mul (factor_le p hp order hy high le_sup_right)
        (inc (le_sup_left : x ≤ x ⊔ y)) (positive x) (factor_nonneg p hp high)
      have bnd := mul_le_mul_of_nonneg_left fg (mul_nonneg (base x) (base y))
      simp only [mass, ite_eq_left hx, ite_eq_left hy, ite_eq_left low, ite_eq_left high,
        Bool.false_eq_true,ite_false,ite_true,mul_one]
      change P x*g x*(P y*factor p y) ≤ P (x ⊓ y)*(P (x ⊔ y)*factor p (x ⊔ y)*g (x ⊔ y))
      calc
        _ = (P x*P y)*(factor p y*g x) := by ring
        _ ≤ _ := bnd
        _ = _ := by rw [balance]; ring
    · have z : mass p y true = 0 := by simp [mass,hy]
      simpa only [z,mul_zero] using rhs
  · have z : mass p x false = 0 := by simp [mass,hx]
    simpa only [z,zero_mul] using rhs

end MathlibExt.Probability.SuccessiveDistinctRankDominance
