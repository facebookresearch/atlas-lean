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
# Quadratic load measurements after named bin mergers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan considers dictionary
collisions and the second frequency moment. These merged-bin measurements and recovery guarantees
are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.MergedBinEnergyMomentInverse
open Finset
variable {I : Type*} [Fintype I]

/-- **Quadratic energy after merging two different bins.** Write $G_{ij}$ for
the mean product of loads in bins $i,j$. The original sum of squares gains twice the
cross term when those two loads are added before squaring.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan considers dictionary
collisions and the second frequency moment. This pair-merge observation is defined here. -/
def readout (G : I → I → ℝ) (i j : I) := (∑ k,G k k)+2*G i j

/-- **Merged-bin energies recover cross moments without an original energy reading.**
For at least three named bins suppose the sum of all entries is known to be equal for two
second-moment tables, as when the total number of keys is fixed. Equality after every
distinct pair merger then forces equal traces and equal cross entries. With equal row sums,
as supplied by equal mean loads at fixed total, the diagonal also agrees. A balanced
random allocation of two keys and a deterministic split illustrate failure on two bins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan defines the quadratic
stream statistic. This pair-merge inverse and its two-bin obstruction are proved here. -/
theorem identify (G H : I → I → ℝ) (many : 3 ≤ Fintype.card I)
    (total : (∑ i, ∑ j, G i j) = ∑ i, ∑ j, H i j) :
    let same := ∀ i j,i≠j → readout G i j=readout H i j
    (same ↔ (∑ i,G i i)=(∑ i,H i i) ∧ ∀ i j,i≠j → G i j=H i j) ∧
      (same → (∀ i,(∑ j,G i j)=∑ j,H i j) → G=H) ∧
      ∃ A B : Bool → Bool → ℝ,A≠B ∧ (∀ i,(∑ j,A i j)=∑ j,B i j) ∧
        ∀ i j,i≠j → readout A i j=readout B i j := by
  classical
  intro same
  let z := fun i j ↦ G i j-H i j; let t := ∑ i,z i i; let n : ℝ := Fintype.card I
  have sz : (3:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast many
  have iff : same ↔ (∑ i,G i i)=(∑ i,H i i) ∧ ∀ i j,i≠j → G i j=H i j := by
    constructor
    · intro h; have off i j (ne : i≠j) : 2*z i j= -t := by
        have e := h i j ne; dsimp [readout] at e
        dsimp [t,z]; rw [sum_sub_distrib]; linarith only [e]
      have row i : ∑ j,2*z i j=2*z i i-(n-1)*t := by
        rw [← sum_erase_add _ _ (mem_univ i)]
        have e := sum_congr (s₁ := (univ : Finset I).erase i) rfl
          (fun j hj ↦ off i j (mem_erase.mp hj).1.symm)
        rw [e,sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card I)]
        dsimp [n]; push_cast; ring
      have eq := sum_congr (s₁ := univ) rfl (fun i _ ↦ row i)
      have zero : (∑ i,∑ j,2*z i j)=0 := by
        dsimp [z]; simp only [← mul_sum,sum_sub_distrib,total,sub_self,mul_zero]
      rw [zero,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at eq
      have annih : (n*(n-1)-2)*t=0 := by change 0=2*t-n*((n-1)*t) at eq; linear_combination eq
      have tz := (mul_eq_zero.mp annih).resolve_left (by
        nlinarith [mul_nonneg (sub_nonneg.mpr sz) (by linarith : 0 ≤ n+2)])
      have tr : (∑ i,G i i)=∑ i,H i i := sub_eq_zero.mp (by simpa [t,z,sum_sub_distrib] using tz)
      exact ⟨tr,fun i j ne ↦ by
        have e := off i j ne; rw [tz,neg_zero] at e; dsimp [z] at e; linarith⟩
    · rintro ⟨tr,off⟩ i j ne; simp [readout,tr,off i j ne]
  refine ⟨iff,?_,?_⟩
  · intro h rows; obtain ⟨_,off⟩ := iff.mp h; funext i j; by_cases ne : i=j
    · subst j; have r := rows i
      rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (H i) (mem_univ i)] at r
      have e := sum_congr (s₁ := univ.erase i) rfl
          (fun j hj ↦ off i j (mem_erase.mp hj).1.symm)
      linarith only [e,r]
    · exact off i j ne
  · let A := fun i j : Bool ↦ if i=j then (2:ℝ) else 0; let B := fun _ _ : Bool ↦ (1:ℝ)
    refine ⟨A,B,?_,?_,?_⟩
    · intro eq; have e := congrFun (congrFun eq false) true; norm_num [A,B] at e
    · intro i; cases i <;> norm_num [A,B,Fintype.sum_bool]
    · intro i j ne; cases i <;> cases j <;> norm_num [A,B,readout,Fintype.sum_bool] at *

end MathlibExt.Combinatorics.MergedBinEnergyMomentInverse
