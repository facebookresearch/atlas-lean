/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Ambiguity of sliding Hamming-weight measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite codewords and received coordinates, pp. 132–134. Vadhan defines finite words and
coordinate errors. The overlapping weight-only observation model and its ambiguity criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SlidingWeightWordAmbiguity
open Finset
variable {R : Type*} {k : ℕ}

/-- **Weight across a block boundary.** Use the suffix of the current block at and
after column $t$ and the prefix of the next block before $t$. Only the sum of their
entries is reported. When entries are zero or one this is a Hamming weight.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite codewords and received coordinates, pp. 132–134. Vadhan describes finite codewords
over symbols. The measurements here retain only weights of overlapping stretches of symbols. -/
def weight (σ : R → R) (x : R → Fin k → ℤ) (i : R) (t : ℕ) :=
  ∑ j,if j.val<t then x (σ i) j else x i j

/-- **Ambiguity of a full sliding-weight readout.** From a base block every block
is reachable by following its successor. Equal reports at all starts mean exactly that
the two arrays differ by column constants summing to zero. For a binary input, there
is a different binary array giving the same reports precisely when one column is always
zero and another is always one. This covers a single block and width zero as well.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite codewords and received coordinates, pp. 132–134. Vadhan specifies binary words as
arrays of symbols. The exact ambiguity criterion for the overlapping weight-only reports is
proved here. -/
theorem classify (σ : R → R) (o : R) (reach : ∀ i, ∃ n, (σ^[n]) o = i) (x : R → Fin k → ℤ) :
    let equal := fun (y : R → Fin k → ℤ) ↦ ∀ i t,weight σ y i t=weight σ x i t
    let bits := fun (y : R → Fin k → ℤ) ↦ ∀ i j,y i j=0 ∨ y i j=1
    (∀ y,equal y ↔ ∃ d : Fin k → ℤ,(∑ j,d j)=0 ∧ ∀ i j,y i j=x i j+d j) ∧
      (bits x → ((∃ y,bits y ∧ y≠x ∧ equal y) ↔
        (∃ j,∀ i,x i j=0) ∧ ∃ j,∀ i,x i j=1)) := by
  classical
  intro equal bits
  have increment (u : R → Fin k → ℤ) i (j : Fin k) :
      weight σ u i (j.val+1)-weight σ u i j.val=u (σ i) j-u i j := by
    dsimp only [weight]; rw [← sum_sub_distrib,Finset.sum_eq_single j]
    · simp
    · intro l _ ne; have hn : l.val≠j.val := fun e ↦ ne (Fin.ext e)
      by_cases h : l.val<j.val <;> simp [h,show (l.val<j.val+1) ↔ l.val<j.val by omega]
    · simp
  have shape (y : R → Fin k → ℤ) : equal y ↔
      ∃ d : Fin k → ℤ,(∑ j,d j)=0 ∧ ∀ i j,y i j=x i j+d j := by
    constructor
    · intro eq; let d := fun j ↦ y o j-x o j
      refine ⟨d,?_,?_⟩
      · dsimp [d]; rw [sum_sub_distrib]; have z := eq o 0; simpa [weight,sub_eq_zero] using z
      · intro i j; obtain ⟨n,rfl⟩ := reach i
        have step i : y (σ i) j-y i j=x (σ i) j-x i j := by
          rw [← increment y,← increment x,eq,eq]
        induction n with
        | zero => simp [d]
        | succ n ih => rw [Function.iterate_succ_apply']; linarith [step ((σ^[n]) o)]
    · rintro ⟨d,zero,rows⟩ i t
      have term j : (if (j : Fin k).val<t then y (σ i) j else y i j)=
          (if j.val<t then x (σ i) j else x i j)+d j := by split_ifs <;> apply rows
      dsimp [weight]; simp_rw [term,sum_add_distrib,zero,add_zero]
  refine ⟨shape,?_⟩; intro bx; constructor
  · rintro ⟨y,byy,ne,eq⟩; obtain ⟨d,zero,rows⟩ := (shape y).mp eq
    have notall : ¬∀ j,d j=0 := by intro all; apply ne; funext i j; simp [rows,all]
    have plus : ∃ j,0<d j := by
      by_contra! no
      exact notall ((sum_eq_zero_iff_of_nonpos (fun j _ ↦ no j)).mp zero · (mem_univ _))
    have minus : ∃ j,d j<0 := by
      by_contra! no
      exact notall ((sum_eq_zero_iff_of_nonneg (fun j _ ↦ no j)).mp zero · (mem_univ _))
    obtain ⟨p,hp⟩ := plus; obtain ⟨m,hm⟩ := minus
    exact ⟨⟨p,fun i ↦ by
      have := rows i p; rcases bx i p with h|h <;> rcases byy i p with z|z <;> omega⟩,
      ⟨m,fun i ↦ by have := rows i m; rcases bx i m with h|h <;> rcases byy i m with z|z <;> omega⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨m,hm⟩⟩; have ne : p≠m := by rintro rfl; linarith [hp o,hm o]
    let d := fun j ↦ (if j=p then (1:ℤ) else 0)-(if j=m then 1 else 0)
    let y := fun i j ↦ x i j+d j
    refine ⟨y,?_,?_,(shape _).mpr ⟨d,by simp [d,sum_sub_distrib],fun _ _ ↦ rfl⟩⟩
    · intro i j; by_cases a : j=p; · subst j; simp [y,d,ne,hp]
      by_cases b : j=m; · subst j; simp [y,d,Ne.symm ne,hm]
      simpa [y,d,a,b] using bx i j
    · intro e; have bad := congrFun (congrFun e o) p; simp [y,d,ne] at bad

end MathlibExt.InformationTheory.SlidingWeightWordAmbiguity
