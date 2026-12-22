/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Final tape constraints on interleavings of two write streams -/

@[expose] public section
namespace MergeWrites
open Finset

/-- **The final contents of a cell are determined by the first matching write in reverse order.**
All lists of writes in this module are given latest first. An untouched cell retains the
supplied initial tape value. Reading in reverse is a representation, not backward machine execution.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, tape writes, §6.2, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies replacement of the addressed symbol. Defined here. -/
def read {I A : Type*} [DecidableEq I] (init : I → A) : List (I × A) → I → A
  | [],i => init i | (j,a)::s,i => if i=j then a else read init s i

/-- **Interleavings retain order within each stream and retain all positional multiplicities.**
The resulting list may contain equal logs several times, once for each tagged schedule.
The empty pair of streams has a single interleaving.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, tape writes, §6.2, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes tape updates by heads. Defined here. -/
def merges {E : Type*} : List E → List E → List (List E)
  | [],r => [r] | a::s,[] => [a::s]
  | a::s,b::r => (merges s (b::r)).map (a::·)++(merges (a::s) r).map (b::·)

/-- **The tape constraint checks the monitored cells, not the full ambient tape.**
Monitored addresses form a finite set. The address type and value alphabet can be infinite.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, tape writes, §6.2, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
tape-read semantics. Defined here. -/
def ok {I A : Type*} [DecidableEq I] [DecidableEq A] (init goal : I → A)
    (S : Finset I) (s : List (I × A)) := decide (∀ i ∈ S,read init s i=goal i)

/-- **The last write to an address resolves its final-value obligation.**
At the next reverse-time choice, a still-required cell must receive its target value.
Earlier writes to resolved or unmonitored addresses impose no condition.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, tape writes, §6.2, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
tape writes. Defined here. -/
def ways {I A : Type*} [DecidableEq I] [DecidableEq A] (init goal : I → A) :
    List (I × A) → List (I × A) → Finset I → Nat
  | [],r,S => (ok init goal S r).toNat | a::s,[],S => (ok init goal S (a::s)).toNat
  | a::s,b::r,S =>
    (if a.1 ∈ S ∧ a.2≠goal a.1 then 0 else ways init goal s (b::r) (S.erase a.1))+
    (if b.1 ∈ S ∧ b.2≠goal b.1 then 0 else ways init goal (a::s) r (S.erase b.1))

/-- **The recurrence counts exactly the interleavings with the prescribed final observations.**
After any pair of suffixes is consumed, only the unvisited monitored addresses remain.
In particular the obligation set is determined by the two consumed suffixes, not their
interleaving order. This permits the recurrence to share a subproblem at equal stream offsets.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, tape writes, §6.2, p. 3; multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes cell updates and multiple heads. Proved here. -/
theorem census {I A : Type*} [DecidableEq I] [DecidableEq A] (init goal : I → A)
    (s t : List (I × A)) (S : Finset I) :
    ways init goal s t S=(merges s t).countP (ok init goal S) ∧
    ∀ u ∈ merges s t,S.filter (fun i => i ∉ u.map Prod.fst)=
      S.filter (fun i => i ∉ s.map Prod.fst ∧ i ∉ t.map Prod.fst) := by
  have head (a : I × A) (l : List (I × A)) (R : Finset I) : ok init goal R (a::l)=
      if a.1 ∈ R ∧ a.2≠goal a.1 then false else ok init goal (R.erase a.1) l := by
    obtain ⟨j,v⟩ := a; apply Bool.eq_iff_iff.mpr
    by_cases bad : j ∈ R ∧ v≠goal j <;> simp [ok,read,bad,Finset.mem_erase] <;> grind
  have num (x y : List (I × A)) (R : Finset I) :
      ways init goal x y R=(merges x y).countP (ok init goal R) := by
    induction x,y using merges.induct generalizing R with
    | case1 y => cases h : ok init goal R y <;> simp [ways,merges,h]
    | case2 a x => cases h : ok init goal R (a::x) <;> simp [ways,merges,h]
    | case3 a x b y il ir =>
      simp only [ways,merges,List.countP_append,List.countP_map,Function.comp_def,head]
      rw [il,ir]; congr 1
      all_goals split_ifs <;> simp_all
  have members (x y : List (I × A)) (u) (m : u ∈ merges x y) (i : I) :
      i ∈ u.map Prod.fst ↔ i ∈ x.map Prod.fst ∨ i ∈ y.map Prod.fst := by
    induction x,y using merges.induct generalizing u with
    | case1 y => simp [merges] at m; subst u; simp
    | case2 a x => simp [merges] at m; subst u; simp
    | case3 a x b y il ir =>
      simp only [merges,List.mem_append,List.mem_map] at m
      rcases m with ⟨v,h,rfl⟩|⟨v,h,rfl⟩
      · simp only [List.map_cons,List.mem_cons]; have eq := il v h
        simp only [List.map_cons,List.mem_cons] at eq; tauto
      · simp only [List.map_cons,List.mem_cons]; have eq := ir v h
        simp only [List.map_cons,List.mem_cons] at eq; tauto
  refine ⟨num ..,?_⟩; intro u h; ext i; simp [members _ _ _ h]

end MergeWrites
