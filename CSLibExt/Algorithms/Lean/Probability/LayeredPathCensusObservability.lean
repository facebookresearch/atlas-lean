/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Observable path multiplicities from time-local edge counts -/

@[expose] public section
namespace PathSplice
open Finset

/-- **At a cut, compatible traces may exchange their remaining futures.**
Only coordinates through the horizon count. The family names whole histories, not
separate independent transitions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite branching
histories. The splice hypothesis is local. Defined here. -/
def Closed {P X : Type*} (s : P → Nat → X) (n : Nat) := ∀ a b k,k≤n → s a k=s b k →
  ∃ c,∀ i≤n,s c i=if i≤k then s a i else s b i

/-- **Edge counts identify all path multiplicities exactly when each path has a private edge.**
Assume a positive finite horizon and a finite splice-closed family of named traces,
distinct on the observed time range. A private edge identifies its trace by time
and consecutive endpoint states. Failure already permits two equally sized samples
of two traces with identical edge counts but different constituent histories.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives finite computation
paths. The marginal identifiability statement is local. Proved here. -/
theorem observe {P X : Type*} [Fintype P] [DecidableEq P] [DecidableEq X] (s : P → Nat → X)
    (n : Nat) (positive : 0 < n) (closed : Closed s n)
    (faithful : ∀ a b, (∀ i ≤ n, s a i = s b i) → a = b) :
    let edge := fun (i : Fin n) p => (s p i.val,s p (i.val+1))
    let read := fun (m : P → Nat) (i : Fin n) (z : X × X) => ∑ p ∈ univ.filter
      (fun p => edge i p=z),m p
    let two := fun a b p : P => (if a=p then 1 else 0)+(if b=p then 1 else 0 : Nat)
    let privateE := ∀ p,∃ i,∀ q,edge i q=edge i p → q=p
    (Function.Injective read ↔ privateE) ∧
      (privateE ↔ ∀ a b c d,read (two a b)=read (two c d) → a=c ∨ a=d) := by
  classical
  intro edge read two privateE
  have recov (priv : privateE) : Function.Injective read := by
    intro f g eq; funext p; obtain ⟨i,unique⟩ := priv p
    have fiber : univ.filter (fun q => edge i q=edge i p)={p} := by
      ext q; simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨unique q,fun e => e ▸ rfl⟩
    have h := congrFun (congrFun eq i) (edge i p); simpa [read,fiber] using h
  have sample (inject : Function.Injective read) a b c d (h : read (two a b)=read (two c d)) :
      a=c ∨ a=d := by
    have e := congrFun (inject h) a; by_contra! neq; simp [two,neq.1.symm,neq.2.symm] at e
  have obs a b i z : read (two a b) i z=
      (if edge i a=z then 1 else 0)+(if edge i b=z then 1 else 0) := by
    dsimp only [read,two]; rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]; simp
  have solve (test : ∀ a b c d,read (two a b)=read (two c d) → a=c ∨ a=d) : privateE := by
    let past := fun k (a b : P) => ∀ i≤k,s a i=s b i
    let future := fun (k : Nat) (a b : P) => ∀ i, k ≤ i → i ≤ n → s a i=s b i
    have split a b k (kn : k≤n) (meet : s a k=s b k) : past k a b ∨ future k a b := by
      obtain ⟨c,hc⟩ := closed a b k kn meet; obtain ⟨d,hd⟩ := closed b a k kn meet.symm
      have swap : read (two a b)=read (two c d) := by
        funext i z; rw [obs,obs]; by_cases before : i.val<k
        · have ci : edge i c=edge i a := Prod.ext (by simpa [before.le] using hc i i.isLt.le)
            (by simpa [show i.val+1≤k by omega] using hc (i.val+1) i.isLt)
          have di : edge i d=edge i b := Prod.ext (by simpa [before.le] using hd i i.isLt.le)
            (by simpa [show i.val+1≤k by omega] using hd (i.val+1) i.isLt)
          rw [ci,di]
        · have post {u v t : P} (eq : s u k=s v k)
              (f : ∀ j≤n,s t j=if j≤k then s u j else s v j) : edge i t=edge i v := by
            apply Prod.ext
            · by_cases same : i.val=k
              · have h₀ := f k kn; simp only [le_refl,ite_true,eq] at h₀
                change s t i.val=s v i.val; rw [same]; exact h₀
              · simpa [show ¬i.val≤k by omega] using f i i.isLt.le
            · simpa [show ¬i.val+1≤k by omega] using f (i.val+1) i.isLt
          rw [post meet hc,post meet.symm hd,add_comm]
      rcases test a b c d swap with eq|eq
      · right; intro i ki ni; by_cases e : i=k
        · simpa [e] using meet
        · simpa [←eq,show ¬i≤k by omega] using hc i ni
      · left; intro i ik; simpa [←eq,ik] using hd i (ik.trans kn)
    intro p; let F := fun k => ∀ q,s q k=s p k → future k q p
    have endOK : F n := by intro q h i ni bound; simpa [le_antisymm ni bound] using h
    have ex : ∃ k,F k := ⟨n,endOK⟩; let k := Nat.find ex
    have fk : F k := Nat.find_spec ex; have kn : k≤n := Nat.find_min' ex endOK
    by_cases zero : k=0
    · refine ⟨⟨0,positive⟩,?_⟩; intro q eq; apply faithful q p; intro j jn
      exact fk q (by simpa [zero] using congrArg Prod.fst eq) j (by omega) jn
    · let i : Fin n := ⟨k-1,by omega⟩; have inc : i.val+1=k := by dsimp [i]; omega
      have bad : ¬F i.val := Nat.find_min ex (by dsimp [i]; omega)
      obtain ⟨r,rbad⟩ := Classical.not_forall.mp bad
      obtain ⟨rmeet,rf⟩ := not_imp.mp rbad
      have pastR := (split r p i.val i.isLt.le rmeet).resolve_right rf
      refine ⟨i,?_⟩; intro q eq
      have qm : s q i.val=s p i.val := congrArg Prod.fst eq
      have qm' : s q k=s p k := by simpa [edge,inc] using congrArg Prod.snd eq
      have pastQ : past i.val q p := by
        rcases split q p i.val i.isLt.le qm with h|fq; · exact h
        rcases split r q i.val i.isLt.le (rmeet.trans qm.symm) with h|h
        · exact fun j jh => (h j jh).symm.trans (pastR j jh)
        · exact (rf (fun j u v => (h j u v).trans (fq j u v))).elim
      apply faithful; intro j jn; by_cases ji : j ≤ i.val
      · exact pastQ j ji
      · exact fk q qm' j (by omega) jn
  exact ⟨⟨fun h => solve (sample h),recov⟩,⟨fun h => sample (recov h),solve⟩⟩

end PathSplice
