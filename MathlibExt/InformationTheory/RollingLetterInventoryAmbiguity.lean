/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Loss of letter order in rolling word reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and received reports, pp. 132–134. Vadhan models codewords by indexed alphabet
symbols. The sliding histogram observation and its ambiguity classification are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RollingLetterInventoryAmbiguity
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Window count across two consecutive blocks.** Cut at a residue boundary and
count a letter over the suffix of the old block followed by the prefix of the new block.
The boundary zero reads one complete old block. The count is written as an integer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and received reports, pp. 132–134. Vadhan describes words over a finite alphabet. The
unordered window readout is defined here. -/
def count {k : ℕ} (w : ℕ → Fin k → A) (t c : ℕ) (a : A) : ℤ :=
  ∑ i : Fin k,if (if i.val < c then w (t+1) i else w t i)=a then 1 else 0

/-- **Rolling inventories preserve all nonconstant residue columns.** Consider a
word of complete equal-width blocks, indexed from zero through $h$. Two words have the same
initial histogram and every crossing-window histogram exactly when their initial histograms
agree and each column is either identical throughout or constant in each word. Hence the
only possible changes reassign the constant columns' labels with unchanged multiplicities.
This includes one-block words and repeated symbols.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, words and received reports, pp. 132–134. Vadhan treats words as indexed symbol sequences.
The rolling inventory model and full reconstruction criterion are proved here. -/
theorem characterize (k h : ℕ) (x y : ℕ → Fin k → A) :
    let start := ∀ a,count x 0 0 a=count y 0 0 a
    let same := start ∧ ∀ t < h,∀ c≤k,∀ a,count x t c a=count y t c a
    same ↔ start ∧ ∀ i : Fin k,(∀ t≤h,x t i=y t i) ∨
      (∀ t≤h,x t i=x 0 i) ∧ ∀ t≤h,y t i=y 0 i := by
  classical
  intro start same; let bit := fun (b a : A) ↦ if b=a then (1:ℤ) else 0
  have step (w : ℕ → Fin k → A) t (j : Fin k) a : count w t (j.val+1) a-count w t j.val a=
      bit (w (t+1) j) a-bit (w t j) a := by
    dsimp [count]; rw [← sum_sub_distrib,sum_eq_single j]
    · simp [bit]
    · intro i _ ne; have nval : i.val≠j.val := fun eq ↦ ne (Fin.ext eq)
      have iff : i.val < j.val+1 ↔ i.val < j.val := by omega
      simp only [iff,sub_self]
    · simp
  constructor
  · rintro ⟨initial,rolling⟩; refine ⟨initial,?_⟩; intro i
    have constant t (ht : t≤h) a : bit (x t i) a-bit (y t i) a=bit (x 0 i) a-bit (y 0 i) a := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have lt : t < h := by omega
        have s := step x t i a; rw [rolling t lt _ (by have v := i.isLt; omega) a,
          rolling t lt _ i.isLt.le a,step y] at s; have old := ih (by omega); omega
    by_cases eq : x 0 i=y 0 i
    · left; intro t ht; by_contra ne; have z := constant t ht (x t i); simp [bit,eq,Ne.symm ne] at z
    · right; constructor <;> intro t ht
      · have z := constant t ht (x 0 i); by_contra ne; simp [bit,Ne.symm eq,ne] at z
        split_ifs at z; omega
      · have z := constant t ht (y 0 i); by_contra ne; simp [bit,eq,ne] at z
        split_ifs at z
  · rintro ⟨initial,cols⟩; refine ⟨initial,?_⟩; intro t ht c _ a
    have delta (i : Fin k) :
        bit (if i.val < c then x (t+1) i else x t i) a-
          bit (if i.val < c then y (t+1) i else y t i) a=
        bit (x 0 i) a-bit (y 0 i) a := by
      rcases cols i with e|⟨ex,ey⟩ <;> by_cases b : i.val < c
      · rw [ite_eq_left b,ite_eq_left b,e _ (by omega),e 0 (by omega),sub_self,sub_self]
      · rw [ite_eq_right b,ite_eq_right b,e _ (by omega),e 0 (by omega),sub_self,sub_self]
      · rw [ite_eq_left b,ite_eq_left b,ex _ (by omega),ey _ (by omega)]
      · rw [ite_eq_right b,ite_eq_right b,ex _ (by omega),ey _ (by omega)]
    have e := sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun i _ ↦ delta i)
    rw [sum_sub_distrib,sum_sub_distrib] at e; change count x t c a-count y t c a=_ at e
    have zero (w : ℕ → Fin k → A) : count w 0 0 a=∑ i : Fin k,bit (w 0 i) a := by
      dsimp [count,bit]; apply sum_congr rfl; intro i _; by_cases e : w 0 i=a <;> simp [e]
    have first := initial a; rw [zero,zero] at first
    rw [first,sub_self] at e; exact sub_eq_zero.mp e

end MathlibExt.InformationTheory.RollingLetterInventoryAmbiguity
