/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Terminal-state ambiguity of finite Mealy observations -/

@[expose] public section
namespace HomingLag
open Finset Cslib.Automata

/-- **One more matching observation advances the possible pairs of distinct terminal states.**
Both states read the same letter and emit the same symbol. A pair that has merged cannot
subsequently split, so the successor set omits the diagonal.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
deterministic Mealy outputs. Defined here. -/
noncomputable def advance {A Q B : Type*} [Fintype Q] [DecidableEq Q]
    (M : MealyMachine Q A B) (S : Finset (Q × Q)) : Finset (Q × Q) := by
  classical
  exact univ.filter (fun z => z.1≠z.2 ∧ ∃ p ∈ S, ∃ a, (M.step p.1 a).2=(M.step p.2 a).2 ∧
    ((M.step p.1 a).1,(M.step p.2 a).1)=z)

/-- **After a finite horizon the possible hidden terminal pairs are stationary forever.**
Start with all ordered distinct initial pairs. After $n$ steps a surviving pair is
exactly a pair of distinct endpoints attained on the same length-$n$ input and identical
outputs from some initial states. The sets decrease. After at most the size of the
initial set they stop changing: if it is then empty every experiment of that length or longer
determines its final state, and otherwise arbitrarily long ambiguous experiments exist.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
Mealy observations. Proved here. -/
theorem horizon {A Q B : Type*} [Fintype Q] [DecidableEq Q] (M : MealyMachine Q A B) :
    let P := (univ : Finset (Q × Q)).filter (fun z => z.1≠z.2)
    let S := fun n => (advance M)^[n] P
    (∀ n x y, (x,y) ∈ S n ↔ x≠y ∧ ∃ p q w, w.length=n ∧
      M.runState p w=x ∧ M.runState q w=y ∧ M.runOut p w=M.runOut q w) ∧
    (∀ n, S (n+1) ⊆ S n) ∧ ∀ k, S (P.card+k)=S P.card := by
  classical
  intro P S; have succ (n : Nat) : S (n+1)=advance M (S n) := Function.iterate_succ_apply' ..
  have snocS (p : Q) (w : List A) (a : A) :
      M.runState p (w++[a])=(M.step (M.runState p w) a).1 := by
    induction w generalizing p with
    | nil => rfl
    | cons b w ih => simp only [List.cons_append, MealyMachine.runState_cons, ih]
  have snocO (p : Q) (w : List A) (a : A) :
      M.runOut p (w++[a])=M.runOut p w++[(M.step (M.runState p w) a).2] := by
    induction w generalizing p with
    | nil => rfl
    | cons b w ih =>
      simp only [List.cons_append, MealyMachine.runOut_cons, MealyMachine.runState_cons, ih]
  have down (n) : S (n+1) ⊆ S n := by
    induction n with
    | zero => intro z h; simpa [S,P,advance] using (show z.1≠z.2 from (mem_filter.mp h).2.1)
    | succ n ih =>
      calc S (n+1+1) = advance M (S (n+1)) := succ _
           _ ⊆ advance M (S n) := by
             intro z h; obtain ⟨ne,p,hp,a,e,f⟩ := (mem_filter.mp h).2
             exact mem_filter.mpr ⟨mem_univ _,ne,p,ih hp,a,e,f⟩
           _ = S (n+1) := (succ n).symm
  constructor
  · intro n; induction n with
    | zero => intro x y; simp [S,P,MealyMachine.runState,MealyMachine.runOut,
        MealyMachine.runFrom]
    | succ n ih =>
      intro x y; rw [succ]; constructor
      · intro h; obtain ⟨ne,⟨u,v⟩,hp,a,e,f⟩ := (mem_filter.mp h).2
        obtain ⟨_,p,q,w,len,l,r,z⟩ := (ih u v).1 hp
        exact ⟨ne,p,q,w++[a],by simp [len],by simpa [snocS,l] using congrArg Prod.fst f,
          by simpa [snocS,r] using congrArg Prod.snd f,by simp [snocO,z,l,r,e]⟩
      · rintro ⟨ne,p,q,w,len,l,r,z⟩; induction w using List.reverseRecOn with
        | nil => simp at len
        | append_singleton w a _ =>
          simp only [snocS,snocO] at l r z
          have distinct : M.runState p w ≠ M.runState q w := by grind
          apply mem_filter.mpr
          refine ⟨mem_univ _,ne,_,(ih _ _).2 ⟨distinct,p,q,w,?_,rfl,rfl,?_⟩,a,?_,?_⟩
          · simpa using len
          · exact List.append_inj_left z (by have := congrArg List.length z; simp at this; omega)
          · have := List.append_inj_right z (by have := congrArg List.length z; simp at this; omega)
            simpa using this
          · exact Prod.ext l r
  · refine ⟨down,?_⟩
    have persist (n : Nat) (eq : S (n+1)=S n) (j : Nat) : S (n+j)=S n := by
      induction j with | zero => rfl | succ j ih => rw [←Nat.add_assoc,succ,ih,←succ,eq]
    by_cases hit : ∃ n≤P.card,S (n+1)=S n
    · obtain ⟨n,le,e⟩ := hit; intro k
      have a := persist n e (P.card-n+k); have b := persist n e (P.card-n)
      simpa only [show n+(P.card-n+k)=P.card+k by omega,show n+(P.card-n)=P.card by omega]
        using a.trans b.symm
    · have bound (n : Nat) (le : n≤P.card+1) : (S n).card+n≤P.card := by
        induction n with
        | zero => simp [S]
        | succ n ih => have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨down n,by grind⟩)
                       have := ih (by omega); omega
      have := bound (P.card+1) le_rfl; omega

/-- **A uniform homing length exists exactly when every word at the finite cutoff homes.**
For each input of that length and any two initial states, equal outputs must imply equal
terminal states. The cutoff is the number of ordered pairs of distinct states, independent
of the input and output alphabets. This does not require identifying the initial state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
describes deterministic Mealy observations. Proved here. -/
theorem test {A Q B : Type*} [Fintype Q] [DecidableEq Q] (M : MealyMachine Q A B) :
    let P := (univ : Finset (Q × Q)).filter (fun z => z.1≠z.2)
    let homes := fun n => ∀ p q w, w.length=n → M.runOut p w=M.runOut q w →
      M.runState p w=M.runState q w
    (∃ n,homes n) ↔ homes P.card := by
  intro P homes; let S := fun n => (advance M)^[n] P
  obtain ⟨mem,down,stays⟩ := horizon M
  have iff (n : Nat) : homes n ↔ S n=∅ := by
    constructor
    · intro h; apply eq_empty_iff_forall_notMem.mpr; rintro ⟨x,y⟩ m
      obtain ⟨ne,p,q,w,len,rfl,rfl,eq⟩ := (mem n x y).1 m; exact ne (h p q w len eq)
    · intro no p q w len eq; by_contra ne
      have bad : (M.runState p w,M.runState q w) ∈ S n :=
        (mem n _ _).2 ⟨ne,p,q,w,len,rfl,rfl,eq⟩
      simp [no] at bad
  refine ⟨?_,fun h => ⟨_,h⟩⟩; rintro ⟨n,yes⟩; apply (iff _).2
  have no := (iff n).1 yes; have later (k : Nat) : S (n+k)=∅ := by
    induction k with
    | zero => exact no
    | succ k ih => exact subset_empty.mp ((down (n+k)).trans ih.subset)
  have fixed : S (P.card+n)=S P.card := stays n
  rw [←fixed,Nat.add_comm]; exact later _

end HomingLag
