/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # A finite test suite for total sequential outputs -/

@[expose] public section
namespace FlushTest
open Finset Cslib.Automata

/-- **The completed output includes the initial, transition and final emissions.**
This is the produced word when all states accept, including a possible nonempty
output on the empty input.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, transition outputs, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes transition outputs. Word chunks and final flushing are local. Defined here. -/
def result {Q A B : Type*} (M : SequentialTransducer Q A B) (w : List A) :=
  M.initOut++M.runOut M.start w++M.finalOut (M.runState M.start w)

/-- **The suite consists of the empty input, the access words and their one-letter extensions.**
Duplicate inputs among these categories are included only once.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, transition outputs, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite alphabets and deterministic state transitions. Defined here. -/
def suite {A : Type*} [Fintype A] [DecidableEq A] (R : Finset (List A)) :=
  insert [] (R ∪ (R ×ˢ (univ : Finset A)).image (fun p => p.1++[p.2]))

private theorem transfer {B : Type*} (u v u' v' f g s t : List B)
    (one : u ++ f = v ++ g) (two : u' ++ f = v' ++ g) : u++s=v++t ↔ u'++s=v'++t := by
  rcases List.append_eq_append_iff.mp one with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
  · rw [←List.append_assoc] at two; have e := List.append_cancel_right two
    rw [←e]; simp [List.append_assoc]
  · rw [←List.append_assoc] at two; have e := List.append_cancel_right two
    rw [e]; simp [List.append_assoc]

private theorem good {T A B : Type*} (G : SequentialTransducer T A B)
    (ok : ∀ q, q ∈ G.accept) (u y) :
      G.Translates u y ↔ result G u=y := by simp [SequentialTransducer.Translates,result,ok]

private def out {T A B : Type*} (G : SequentialTransducer T A B) z := G.initOut++G.runOut G.start z

private theorem form {T A B : Type*} (G : SequentialTransducer T A B) (z : List A) (a : A) :
    result G (z++[a])=
            out G z++(G.runOut (G.runState G.start z) [a]++
              G.finalOut (G.runState (G.runState G.start z) [a])) := by
          simp [result,out,G.runOut_append,G.runState_append,List.append_assoc]

/-- **Agreement on the access suite certifies equality of all completed word outputs.**
Every reachable state pair must have an access word in the supplied finite set. The
machines share input and output alphabets, but need not have the same states, emit
at the same clocks or use the same final words. No input is rejected. Each discrepancy
has a witness in the suite, whose size is at most one plus its access count times one
more than the alphabet size.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, transition outputs, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
deterministic output machines. Proved here. -/
theorem equivalence {Q P A B : Type*} [Fintype A] [DecidableEq A]
    (M : SequentialTransducer Q A B) (N : SequentialTransducer P A B)
    (allM : ∀ q, q ∈ M.accept) (allN : ∀ p, p ∈ N.accept) (R : Finset (List A))
    (access : ∀ w, ∃ r ∈ R, M.runState M.start r = M.runState M.start w ∧
      N.runState N.start r = N.runState N.start w) :
    (∀ w y,M.Translates w y ↔ N.Translates w y) ↔
      (∀ w ∈ suite R,result M w=result N w) ∧ (suite R).card≤1+R.card*(1+Fintype.card A) := by
  classical
  have bound : (suite R).card≤1+R.card*(1+Fintype.card A) := by
    let S := (R ×ˢ (univ : Finset A)).image (fun p => p.1++[p.2])
    have h := card_image_le (s:=R ×ˢ (univ : Finset A)) (f:=fun p => p.1++[p.2])
    have u := card_union_le R S; have v := card_insert_le [] (R ∪ S)
    change S.card≤_ at h; simp only [card_product,card_univ] at h
    change (insert [] (R ∪ S)).card≤_; rw [Nat.mul_add,Nat.mul_one]; omega
  constructor
  · intro eq; refine ⟨?_,bound⟩; intro w _
    have e := (eq w (result M w)).1 ((good M allM ..).2 rfl); exact ((good N allN ..).1 e).symm
  · rintro ⟨check,_⟩
    have test (w : List A) : result M w=result N w := by
      induction w using List.reverseRecOn with
      | nil => exact check [] (mem_insert_self ..)
      | append_singleton w a ih =>
        obtain ⟨r,rm,em,en⟩ := access w
        have hit := check r (mem_insert_of_mem (mem_union_left _ rm))
        have next := check (r++[a]) (mem_insert_of_mem (mem_union_right _
          (mem_image.mpr ⟨(r,a),mem_product.mpr ⟨rm,mem_univ _⟩,rfl⟩)))
        let f := M.finalOut (M.runState M.start w); let g := N.finalOut (N.runState N.start w)
        change out M w++f=out N w++g at ih; unfold result at hit; rw [em,en] at hit
        change out M r++f=out N r++g at hit
        rw [form,form,em,en] at next; rw [form,form]
        exact (transfer _ _ _ _ _ _ _ _ hit ih).1 next
    intro w y; rw [good M allM,good N allN,test]

/-- **Every finite pair of machines has a test family of bounded size.**
There is no requirement that all product states be reachable. One can compare two
total machines on at most one plus the product-state count times one more than the
input-alphabet size, with no restriction on final emission lengths.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 5, transition outputs, pp. 17–18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies finite state sets and deterministic runs. Proved here. -/
theorem finiteSuite {Q P A B : Type*} [Fintype Q] [Fintype P] [Fintype A]
    (M : SequentialTransducer Q A B) (N : SequentialTransducer P A B)
    (allM : ∀ q, q ∈ M.accept) (allN : ∀ p, p ∈ N.accept) :
    ∃ T : Finset (List A),T.card≤1+Fintype.card (Q × P)*(1+Fintype.card A) ∧
      ((∀ w y,M.Translates w y ↔ N.Translates w y) ↔ ∀ w ∈ T,result M w=result N w) := by
  classical
  let state (w : List A) := (M.runState M.start w,N.runState N.start w)
  let rep (u : Q × P) : List A := if h : ∃ w,state w=u then h.choose else []
  let R := univ.image rep
  have ac (w) : ∃ r ∈ R,M.runState M.start r=M.runState M.start w ∧
      N.runState N.start r=N.runState N.start w := by
    have h : ∃ v,state v=state w := ⟨w,rfl⟩
    have e : state (rep (state w))=state w := by simp only [rep,dite_eq_left h]; exact h.choose_spec
    exact ⟨rep (state w),mem_image_of_mem _ (mem_univ _),congrArg (Prod.fst (β:=P)) e,
      congrArg (Prod.snd (α:=Q)) e⟩
  have cap : R.card≤Fintype.card (Q × P) := (card_image_le).trans_eq card_univ
  have raw : (suite R).card≤1+R.card*(1+Fintype.card A) := by
    dsimp only [suite]; apply (card_insert_le ..).trans
    have h := card_union_le R ((R ×ˢ (univ : Finset A)).image (fun p => p.1++[p.2]))
    have l := card_image_le (s:=R ×ˢ (univ : Finset A)) (f:=fun p => p.1++[p.2]);
    simp only [card_product,card_univ] at l; rw [Nat.mul_add,Nat.mul_one]; omega
  refine ⟨suite R,raw.trans (by gcongr),?_⟩; rw [equivalence M N allM allN R ac]; simp [raw]

end FlushTest
