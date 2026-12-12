/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Ordered rank relabeling under priced substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan measures received-word
disagreement at individual coordinates. The rank slack extension and mask characterization are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RankSlackWordReconstruction
open Finset
variable {I : Type*} [Fintype I]

/-- **Order-preserving relabeling of template ranks.** A strictly increasing
sequence supplies labels for ranks zero through $m$, with the last label at most $B$.
Only these ranks are read. Extending the sequence beyond the template has no effect.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan describes words through their
symbol coordinates. The ordered relabeling constraint is defined here. -/
def legal (m B : ℕ) (f : ℕ → ℕ) := StrictMono f ∧ f m ≤ B

/-- **Rank slack characterizes the sites that can survive substitutions.** Suppose
the template ranks run from zero to $m$ and the label alphabet is zero through $B$.
A retained observation must be at least its rank and exceed it by at most $B-m$.
Those excesses must be nondecreasing in rank, hence equal at tied ranks. Provided $m≤B$,
these tests suffice even for sparse retained ranks. The same criterion gives the exact
weighted repair budgets by charging the excluded sites. Prices may be zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan measures disagreements at
word coordinates. This rank-preserving extension test and weighted substitution characterization
are proved here. -/
theorem masks [DecidableEq I] (m B : ℕ) (rk x price : I → ℕ) (mx : ∀ i, rk i ≤ m) :
    let d := fun i ↦ x i-rk i
    let fits := fun S : Finset I ↦ m ≤ B ∧ (∀ i∈S,rk i ≤ x i ∧ d i ≤ B-m) ∧
      ∀ i∈S,∀ j∈S,rk i ≤ rk j → d i ≤ d j
    (∀ S : Finset I,(∃ f,legal m B f ∧ ∀ i∈S,f (rk i)=x i) ↔ fits S) ∧
      ∀ b,(∃ f,legal m B f ∧ (∑ i,if f (rk i)=x i then 0 else price i) ≤ b) ↔
        ∃ S : Finset I,fits S ∧ (∑ i ∈ univ.filter (· ∉ S),price i) ≤ b := by
  classical
  intro d fits
  have test S : (∃ f,legal m B f ∧ ∀ i∈S,f (rk i)=x i) ↔ fits S := by
    constructor
    · rintro ⟨f,valid,h⟩; have idl (k : ℕ) : k ≤ f k := valid.1.id_le k
      have mono : Monotone (fun k ↦ f k-k) := monotone_nat_of_le_succ (fun k ↦ by
        change f k-k ≤ f (k+1)-(k+1)
        have e : f k < f (k+1) := valid.1 (Nat.lt_succ_self k)
        have v := idl k; have z := idl (k+1); omega)
      refine ⟨(idl m).trans valid.2,?_,?_⟩
      · intro i hi; dsimp [d]; rw [← h i hi]
        exact ⟨idl _,(mono (mx i)).trans (Nat.sub_le_sub_right valid.2 _)⟩
      · intro i hi j hj le; dsimp [d]; rw [← h i hi,← h j hj]; exact mono le
    · rintro ⟨cap,bound,asc⟩; let V := fun k ↦ (S.filter (fun i ↦ rk i ≤ k)).sup d
      have mono : Monotone V := by
        intro k l le; apply Finset.sup_le; intro i hi
        exact le_sup (mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩)
      have endBound : V m ≤ B-m := by
        apply Finset.sup_le; intro i hi; exact (bound _ (mem_filter.mp hi).1).2
      refine ⟨fun k ↦ k+V k,⟨fun i j lt ↦ Nat.add_lt_add_of_lt_of_le lt (mono lt.le),
        by dsimp; omega⟩,?_⟩
      intro i hi; have eq : V (rk i)=d i := by
        apply le_antisymm _ (le_sup (f := d) (mem_filter.mpr
          (show i∈S ∧ rk i ≤ rk i from ⟨hi,le_rfl⟩)))
        apply Finset.sup_le; intro j hj; exact asc j (mem_filter.mp hj).1 i hi (mem_filter.mp hj).2
      dsimp only; rw [eq]; dsimp [d]; have le := (bound i hi).1; omega
  refine ⟨test,?_⟩; intro b; constructor
  · rintro ⟨f,ok,fee⟩; let S := univ.filter (fun i ↦ f (rk i)=x i)
    refine ⟨S,(test S).mp ⟨f,ok,fun i hi ↦ (mem_filter.mp hi).2⟩,?_⟩
    rw [sum_filter]; apply le_trans _ fee; apply sum_le_sum; intro i _
    by_cases eq : f (rk i)=x i <;> simp [S,eq]
  · rintro ⟨S,fit,fee⟩; obtain ⟨f,ok,hit⟩ := (test S).mpr fit
    refine ⟨f,ok,le_trans ?_ fee⟩; rw [sum_filter]; apply sum_le_sum; intro i _
    by_cases hi : i∈S
    · simp [hi,hit i hi]
    · simp only [hi,not_false_eq_true,ite_true]; split_ifs <;> omega

end MathlibExt.InformationTheory.RankSlackWordReconstruction
