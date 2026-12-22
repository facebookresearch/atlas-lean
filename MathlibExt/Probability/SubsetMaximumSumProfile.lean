/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Reconstructing finite score populations from expected maxima

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical sampling, pp. 24–25. Vadhan estimates numerical oracle averages. Sampling
without replacement and the inverse from maximum profiles are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SubsetMaximumSumProfile

/-- **Aggregate maximum by sample size.** List the population in descending order,
allowing equal values. For samples of size $k+1$, the leading entry contributes its value
once for each choice of $k$ other sites, while samples omitting it retain the tail profile.
The profile is zero beyond the population. Site subsets, not distinct value sets, are counted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical sampling, pp. 24–25. Vadhan studies numerical sampling. This
without-replacement maximum profile is defined here. -/
def profile : List ℝ → ℕ → ℝ
  | [],_ => 0
  | x::xs,k => (xs.length.choose k:ℝ)*x+profile xs k

/-- **Recover descending scores from maximum totals alone.** At a known population
size, the maximum total for a full sample is the largest value. Subtract its contribution
at each smaller size and continue on the residual population. This inverse works for arbitrary
reported totals on the valid sizes. Such a vector comes from sample maxima of a descending
population exactly when its decoded entries are descending; in that case it has just one
realization, including all tied ranks. There is no constraint on unused coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical sampling, pp. 24–25. Vadhan averages numerical observations. The reconstruction
and feasibility test for subset maxima are proved here. -/
def decode : ℕ → (ℕ → ℝ) → List ℝ
  | 0,_ => []
  | n+1,r => r n::decode n (fun k ↦ r k-(n.choose k:ℝ)*r n)

/-- **Exact image and uniqueness of the maximum profile.** The first $n$ totals
represent sizes one through $n$. The reconstructed list is the unique possible ranked
population precisely when it is in descending order. The empty population is included.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, numerical sampling, pp. 24–25. Vadhan treats numerical sampling. The inverse theorem with
ties and without-replacement subsets is proved here. -/
theorem reconstruct (n : ℕ) (r : ℕ → ℝ) :
    (decode n r).length=n ∧ (∀ k,k < n → profile (decode n r) k=r k) ∧
      (∀ xs : List ℝ,xs.length=n → (∀ k,k < n → profile xs k=r k) → xs=decode n r) ∧
      ((∃ xs : List ℝ,xs.length=n ∧ xs.Pairwise (· ≥ ·) ∧ ∀ k,k < n → profile xs k=r k) ↔
        (decode n r).Pairwise (· ≥ ·)) := by
  have outside (xs : List ℝ) (k : ℕ) (hk : xs.length ≤ k) : profile xs k=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have lt : xs.length < k := by simpa using hk
      rw [profile,Nat.choose_eq_zero_of_lt lt,Nat.cast_zero,zero_mul,zero_add,ih lt.le]
  have len n (r : ℕ → ℝ) : (decode n r).length=n := by
    induction n generalizing r with
    | zero => rfl
    | succ n ih => simp [decode,ih]
  have fit n (r : ℕ → ℝ) k (lt : k < n) : profile (decode n r) k=r k := by
    induction n generalizing r k with
    | zero => omega
    | succ n ih =>
      rw [decode,profile,len]; by_cases top : k=n
      · subst k; rw [outside _ _ (len ..).le,Nat.choose_self]; simp
      · rw [ih _ _ (by omega)]; ring
  have unique n (r : ℕ → ℝ) (xs : List ℝ) (size : xs.length=n)
      (eq : ∀ k,k < n → profile xs k=r k) : xs=decode n r := by
    induction xs generalizing n r with
    | nil => simp at size; subst n; rfl
    | cons x xs ih =>
      subst n; have mx := eq xs.length (by simp)
      rw [profile,Nat.choose_self,outside xs _ le_rfl] at mx
      simp only [Nat.cast_one,one_mul,add_zero] at mx; rw [List.length_cons,decode]; congr 1
      apply ih _ _ rfl; intro k hk; have e := eq k (by simp; omega); rw [profile] at e
      rw [← mx]; linarith only [e]
  refine ⟨len _ _,fit _ _,unique _ _,⟨?_,?_⟩⟩
  · rintro ⟨xs,size,ord,eq⟩; rwa [← unique _ _ _ size eq]
  · intro ord; exact ⟨_,len _ _,ord,fit _ _⟩

end MathlibExt.Probability.SubsetMaximumSumProfile
