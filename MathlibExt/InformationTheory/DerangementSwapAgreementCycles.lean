/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Single-transposition probes of a permutation word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and coordinate agreement, pp. 132–134. Vadhan measures agreement with received
words. The restricted reference family and independent cycle-reversal ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DerangementSwapAgreementCycles
open Finset Equiv
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Agreement count against a single transposition of the identity reference.**
View a permutation as a word indexed by its own alphabet. Count equal coordinates, without
normalizing by the alphabet size. Probes at distinct indices swap their two reference letters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and coordinate agreement, pp. 132–134. Vadhan compares a received word with a
reference by coordinate agreement. The restricted family of integer probes is defined here. -/
def agreements (f : Equiv.Perm I) (i j : I) := (univ.filter (fun t ↦ f t=swap i j t)).card

private theorem report (f : Equiv.Perm I) (der : ∀ i, f i ≠ i) i j (ne : i ≠ j) :
    agreements f i j=(if f i=j then 1 else 0)+(if f j=i then 1 else 0) := by
  classical
  dsimp [agreements]; rw [card_filter]; rw [← add_sum_erase _ _ (mem_univ i)]
  rw [← add_sum_erase _ _ (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)]
  have z k (hk : k∈(univ.erase i).erase j) :
      (if f k=swap i j k then 1 else 0 : ℕ)=0 := by
    rw [swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1]
    simp [der]
  simp only [sum_eq_zero z,swap_apply_left,swap_apply_right,add_zero]

/-- **The only invisible changes to a derangement reverse entire permutation cycles.**
For two fixed-point-free permutations of a finite alphabet, agreement on all distinct-pair
swap probes is equivalent to selecting forward or backward traversal at every site, with
the selection invariant under the first permutation. In particular, globally reversing a
derangement preserves every reading. Choices on two-cycles do not change the word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and coordinate agreement, pp. 132–134. Vadhan measures word agreement on
finite alphabets. This classification for a transposition-only reference family is proved here.
-/
theorem fibers (f g : Equiv.Perm I) (df : ∀ i, f i ≠ i) (dg : ∀ i, g i ≠ i) :
    ((∀ i j,i≠j → agreements f i j=agreements g i j) ↔
      ∃ s : I → Bool,(∀ i,s (f i)=s i) ∧ ∀ i,g i=if s i then f i else f.symm i) ∧
      (∀ i j,i≠j → agreements f i j=agreements f.symm i j) := by
  classical
  have local' i j (ne : i≠j) := report f df i j ne
  have back i j : f.symm i=j ↔ f j=i := (f.symm_apply_eq).trans eq_comm
  constructor
  · constructor
    · intro obs; let s := fun i ↦ decide (g i=f i)
      have cnt i j (ne : i≠j) : (if f i=j then 1 else 0)+(if f j=i then 1 else 0)=
          (if g i=j then 1 else 0)+(if g j=i then 1 else 0) := by
        rw [← local' i j ne,← report g dg i j ne,obs i j ne]
      have dir i : g i=f i ∨ g i=f.symm i := by
        have z := cnt i (g i) (dg i).symm; by_cases h : f i=g i; · exact Or.inl h.symm
        right; apply f.eq_symm_apply.mpr; by_contra no
        by_cases rev : g (g i)=i <;> norm_num [h,no,rev] at z
      have prop i : g (f i)=f (f i) ↔ g i=f i := by
        have z := cnt i (f i) (df i).symm
        have di := dir i; have dj := dir (f i); rw [symm_apply_apply] at dj
        by_cases circle : f (f i)=i
        · have inv : f.symm i=f i := (back ..).mpr circle
          rw [inv,or_self] at di; rw [circle,or_self] at dj; simp [circle,di,dj]
        · by_cases fw : g i=f i
          · have no : g (f i)≠i := by
              intro rev; norm_num [circle,fw,rev] at z
            exact iff_of_true (dj.resolve_right no) fw
          · have rev : g (f i)=i := by
              by_contra no; norm_num [circle,fw,no] at z
            exact iff_of_false (fun v ↦ circle (v.symm.trans rev)) fw
      refine ⟨s,fun i ↦ by simp only [s,prop],?_⟩
      intro i; by_cases h : g i=f i
      · simp [s,h]
      · simpa [s,h] using (dir i).resolve_left h
    · rintro ⟨s,stable,row⟩ i j ne; rw [local' i j ne,report g dg i j ne]
      have none (k l : I) (h : s k≠s l) : f k≠l ∧ f.symm k≠l := by
        constructor
        · intro e; exact h ((stable k).symm.trans (congrArg s e))
        · intro e; exact h ((congrArg s ((back k l).mp e)).symm.trans (stable l))
      rw [row i,row j]; cases u : s i <;> cases v : s j
      · simp only [Bool.false_eq_true,ite_false,back]; exact add_comm ..
      · have no := none i j (by simp [u,v]); have rev := none j i (by simp [u,v])
        simp [no.1,no.2,rev.1]
      · have no := none i j (by simp [u,v]); have rev := none j i (by simp [u,v])
        simp [no.1,rev.2,rev.1]
      · rfl
  · intro i j ne; have dinv k : f.symm k≠k := fun h ↦ df k ((back ..).mp h)
    rw [local' i j ne,report f.symm dinv i j ne]; simp only [back]; exact add_comm ..

end MathlibExt.InformationTheory.DerangementSwapAgreementCycles
