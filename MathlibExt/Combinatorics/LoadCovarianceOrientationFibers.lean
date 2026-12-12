/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-home bucket routing from load moments

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hashing and second moments, pp. 66–69. Vadhan discusses hash addresses and second
moments of sums. This two-home routing scheme and its circulation ambiguity from moment
observations are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LoadCovarianceOrientationFibers
open Finset
variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **Expected independent two-home load.** For each pair $i<j$ there is one key;
its chance of taking the lower endpoint is the entry $p_{ij}$. A deterministic entry can
represent a fixed placement. Only the upper triangle is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hashing and second moments, pp. 66–69. Vadhan discusses keys and hash addresses.
This independent two-home table is defined here. -/
def load (p : I → I → ℝ) (i : I) :=
  (∑ j,if i < j then p i j else 0)+∑ j,if j < i then 1-p j i else 0

/-- **Covariances leave precisely balanced complementary flips.** For distinct
buckets their only shared random key contributes minus its Bernoulli variance to load
covariance. Two independent two-home tables have the same means and off-diagonal covariances
exactly when each changed probability is complemented and the signed changes balance at
every bucket. If every nonzero change would increase a common potential in its direction,
balance rules it out. In contrast, the three edges of a triangle can change together without
altering either observation, even with all routing probabilities strictly interior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3–3.5.4, hashing and second moments, pp. 66–69. Vadhan analyzes hash addressing and second
moments. The ambiguity criterion and its potential certificate are proved here. -/
theorem fibers (p q : I → I → ℝ) :
    let d := fun i j ↦ if i < j then q i j-p i j else 0
    let cov := fun (z : I → I → ℝ) i j ↦ -(z i j*(1-z i j))
    let same := (∀ i,load p i=load q i) ∧ ∀ i j,i < j → cov p i j=cov q i j
    (same ↔ (∀ i,(∑ j,d i j)=∑ j,d j i) ∧ ∀ i j,i < j → p i j=q i j ∨ p i j+q i j=1) ∧
      (same → ∀ v : I → ℝ,(∀ i j,d i j≠0 → 0 < d i j*(v j-v i)) → ∀ i j,i < j → p i j=q i j) ∧
      ∃ u t : Fin 3 → Fin 3 → ℝ,(∀ i,load u i=load t i) ∧
        (∀ i j,i < j → 0 < u i j ∧ u i j < 1 ∧ u i j≠t i j ∧ u i j+t i j=1) := by
  classical
  intro d cov same
  have bal i : load q i-load p i=(∑ j,d i j)-(∑ j,d j i) := by
    dsimp [load,d]; rw [show ∀ a b c e : ℝ,a+b-(c+e)=(a-c)-(e-b) by intros; ring]
    simp only [← sum_sub_distrib]; apply sum_congr rfl; intro j _; split_ifs <;> ring
  have iff : same ↔ (∀ i,(∑ j,d i j)=∑ j,d j i) ∧ ∀ i j,i < j → p i j=q i j ∨ p i j+q i j=1 := by
    constructor
    · rintro ⟨l,c⟩; refine ⟨fun i ↦ by linarith only [bal i,l i],?_⟩; intro i j lt
      have e : (p i j-q i j)*(p i j+q i j-1)=0 := by dsimp [cov] at c; linear_combination c i j lt
      rcases mul_eq_zero.mp e with e|e
      · exact Or.inl (sub_eq_zero.mp e)
      · right; linarith only [e]
    · rintro ⟨b,c⟩; refine ⟨fun i ↦ by linarith only [bal i,b i],?_⟩; intro i j lt
      rcases c i j lt with e|e
      · simp [cov,e]
      · dsimp [cov]; rw [show q i j=1-p i j by linarith only [e]]; ring
  refine ⟨iff,?_,?_⟩
  · intro h v pos i j lt; have b := (iff.mp h).1
    have zero : (∑ i,∑ j,d i j*(v j-v i))=0 := by
      simp_rw [mul_sub,sum_sub_distrib]; rw [sum_comm (f := fun i j ↦ d i j*v j)]
      simp_rw [← sum_mul,b]; ring
    have nn i j : 0 ≤ d i j*(v j-v i) := by
      by_cases e : d i j=0
      · simp [e]
      · exact (pos i j e).le
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))).mp zero
    have hit := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp
      (row i (mem_univ i)) j (mem_univ j)
    by_contra ne
    have nz : d i j≠0 := by simpa [d,lt] using sub_ne_zero.mpr (Ne.symm ne)
    exact (pos i j nz).ne' hit
  · let u := fun i j : Fin 3 ↦ if i=0 ∧ j=2 then (1/3:ℝ) else 2/3
    refine ⟨u,fun i j ↦ 1-u i j,?_,?_⟩
    · intro i; fin_cases i <;> norm_num [load,u,Fin.sum_univ_three]
    · intro i j _; dsimp [u]; split_ifs <;> norm_num

end MathlibExt.Combinatorics.LoadCovarianceOrientationFibers
