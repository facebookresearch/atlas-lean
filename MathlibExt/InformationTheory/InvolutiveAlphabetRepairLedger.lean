/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Global alphabet transpositions followed by substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan measures disagreement by
corrupted coordinates. The budget of disjoint global alphabet swaps, probe ledger and pivot
recursion are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.InvolutiveAlphabetRepairLedger
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Possible agreement gain with a specified pair count.** In a joint symbol table
$M$, an entry counts sites with one given original and reported letter. On a finite menu $S$
choose a permutation which is its own inverse. Exactly $2k$ moved letters represent $k$ disjoint
swaps. The signed gain compares the new agreements on the menu to doing nothing. Entries may
also be arbitrary integer scores. Letters outside the menu contribute no change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan counts differences between
words at corresponding positions. The global relabeling gain is defined here. -/
def attainable (M : A → A → ℤ) (S : Finset A) (k : ℕ) (g : ℤ) :=
  ∃ f : A → A,(∀ i ∈ S,f i∈S ∧ f (f i)=i) ∧
    (∑ i ∈ S,if f i=i then 0 else 1)=2*k ∧ (∑ i ∈ S,(M i (f i)-M i i))=g

/-- **Single-swap measurements determine the complete relabeling frontier.** On a
finite alphabet menu with a specified pivot, feasible pair count and total gain have two
possibilities: leave the pivot unchanged, or spend a pair on a partner and solve on the menu
without either endpoint. In the latter case subtract just the gain of that one swap from the
requested gain. Consequently two joint symbol tables with the same single-swap gains give
the same attainable gains for every pair count, including zero. For a word the remaining
substitution count is its original number of mismatches minus the gain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and substitution distance, pp. 132–134. Vadhan defines substitution
distance. This disjoint-swap frontier and sufficiency of the single-swap scores are proved here.
-/
theorem frontier (M : A → A → ℤ) :
    let w := fun (N : A → A → ℤ) i j ↦ N i j-N i i+(N j i-N j j)
    (∀ (S : Finset A) a,a∈S → ∀ k g,attainable M S k g ↔ attainable M (S.erase a) k g ∨
      ∃ b ∈ S.erase a,∃ m,k=m+1 ∧ attainable M ((S.erase a).erase b) m (g-w M a b)) ∧
    (∀ N,(∀ i j,i≠j → w N i j=w M i j) → ∀ S k g,attainable N S k g ↔ attainable M S k g) := by
  classical
  intro w
  have step (N : A → A → ℤ) (S : Finset A) a (ha : a∈S) k g :
      attainable N S k g ↔ attainable N (S.erase a) k g ∨
      ∃ b ∈ S.erase a,∃ m,k=m+1 ∧ attainable N ((S.erase a).erase b) m (g-w N a b) := by
    let U := S.erase a
    have split (f : A → A) :
        (∑ i ∈ U,if f i=i then 0 else (1:ℕ))+(if f a=a then 0 else 1)=
            (∑ i ∈ S,if f i=i then 0 else 1) ∧
        (∑ i ∈ U,(N i (f i)-N i i))+(N a (f a)-N a a)=(∑ i ∈ S,(N i (f i)-N i i)) :=
      ⟨sum_erase_add _ _ ha,sum_erase_add _ _ ha⟩
    constructor
    · rintro ⟨f,ok,budget,score⟩; obtain ⟨cnt,val⟩ := split f; rw [budget] at cnt; rw [score] at val
      by_cases fixed : f a=a
      · left; refine ⟨f,?_,?_,?_⟩
        · intro i hi; obtain ⟨ne,mem⟩ := mem_erase.mp hi; obtain ⟨im,back⟩ := ok i mem
          exact ⟨mem_erase.mpr ⟨fun e ↦ ne (back.symm.trans ((congrArg f e).trans fixed)),im⟩,back⟩
        · simpa [fixed] using cnt
        · simpa [fixed] using val
      · let b := f a; have ba : b≠a := fixed; obtain ⟨ib,back⟩ := ok a ha; change f b=a at back
        have hb : b∈U := mem_erase.mpr ⟨ba,ib⟩; let V := U.erase b
        have less := sum_erase_add U (fun i ↦ if f i=i then 0 else (1:ℕ)) hb
        have gain := sum_erase_add U (fun i ↦ N i (f i)-N i i) hb
        simp only [ite_eq_right fixed] at cnt; rw [back,ite_eq_right (Ne.symm ba)] at less
        refine Or.inr ⟨b,hb,k-1,by omega,f,?_,by
          change (∑ i ∈ U.erase b,if f i=i then 0 else (1:ℕ))=2*(k-1); omega,?_⟩
        · intro i hi; obtain ⟨nb,iu⟩ := mem_erase.mp hi; obtain ⟨na,is⟩ := mem_erase.mp iu
          obtain ⟨fs,fi⟩ := ok i is
          exact ⟨mem_erase.mpr ⟨fun e ↦ na (fi.symm.trans ((congrArg f e).trans back)),
            mem_erase.mpr ⟨fun e ↦ nb (fi.symm.trans (congrArg f e)),fs⟩⟩,fi⟩
        · rw [back] at gain; dsimp [w]
          change (∑ i ∈ U.erase b,(N i (f i)-N i i))=_
          change _+(N a b-N a a)=g at val; linarith only [gain,val]
    · rintro (⟨f,ok,ct,sc⟩|⟨b,hb,m,rfl,f,ok,ct,sc⟩)
      · let v := Function.update f a a; have va : v a=a := Function.update_self ..
        have on i (hi : i∈U) : v i=f i := Function.update_of_ne (mem_erase.mp hi).1 ..
        obtain ⟨cnt,val⟩ := split v; refine ⟨v,?_,?_,?_⟩
        · intro i hi; by_cases eq : i=a; · subst i; simp [va,ha]
          have iu : i∈U := mem_erase.mpr ⟨eq,hi⟩; obtain ⟨mem,fi⟩ := ok i iu
          rw [on i iu,on _ mem]; exact ⟨(mem_erase.mp mem).2,fi⟩
        · rw [← cnt]; simp only [va,ite_true,add_zero]
          exact (sum_congr rfl (fun i hi ↦ by rw [on i hi])).trans ct
        · rw [← val,va,sub_self,add_zero]
          exact (sum_congr rfl (fun i hi ↦ by rw [on i hi])).trans sc
      · let V := U.erase b; have ba := (mem_erase.mp hb).1
        let v := fun i ↦ if i=a then b else if i=b then a else f i
        have va : v a=b := by simp [v]
        have vb : v b=a := by simp [v,ba]
        have on i (h : i∈V) : v i=f i := by
          obtain ⟨nb,mem⟩ := mem_erase.mp h; simp [v,nb,(mem_erase.mp mem).1]
        obtain ⟨cnt,val⟩ := split v
        have cnt' := sum_erase_add U (fun i ↦ if v i=i then 0 else (1:ℕ)) hb
        have gain := sum_erase_add U (fun i ↦ N i (v i)-N i i) hb
        refine ⟨v,?_,?_,?_⟩
        · intro i hi; by_cases e : i=a; · subst i; simp [va,vb,(mem_erase.mp hb).2]
          by_cases t : i=b; · subst i; simp [va,vb,ha]
          have mem : i∈V := mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hi⟩⟩; obtain ⟨good,fi⟩ := ok i mem
          rw [on i mem,on _ good]; exact ⟨(mem_erase.mp (mem_erase.mp good).2).2,fi⟩
        · have c : (∑ i ∈ V,if v i=i then 0 else (1:ℕ))=2*m :=
            (sum_congr rfl (fun i hi ↦ by rw [on i hi])).trans ct
          rw [va,ite_eq_right ba] at cnt; rw [vb,ite_eq_right (Ne.symm ba)] at cnt'
          dsimp only [V] at c; omega
        · have z : (∑ i ∈ V,(N i (v i)-N i i))=g-w N a b :=
            (sum_congr rfl (fun i hi ↦ by rw [on i hi])).trans sc
          rw [va] at val; rw [vb] at gain; dsimp [V,w] at z; linarith only [z,val,gain]
  refine ⟨step M,?_⟩; intro N same S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro k g; by_cases ne : S.Nonempty
    · obtain ⟨a,ha⟩ := ne; rw [step N S a ha,step M S a ha,ih _ (erase_ssubset ha)]
      apply or_congr_right; constructor <;> rintro ⟨b,hb,m,e,rest⟩ <;> refine ⟨b,hb,m,e,?_⟩
      · rw [← same _ _ (Ne.symm (mem_erase.mp hb).1)]
        exact (ih _ ((erase_ssubset hb).trans (erase_ssubset ha)) _ _).mp rest
      · rw [same _ _ (Ne.symm (mem_erase.mp hb).1)]
        exact (ih _ ((erase_ssubset hb).trans (erase_ssubset ha)) _ _).mpr rest
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp [attainable]

end MathlibExt.InformationTheory.InvolutiveAlphabetRepairLedger
