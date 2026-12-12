/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! # An exact-square suffix clock -/

@[expose] public section
namespace SquareSuffix

private def reach {A Q : Type*} (M : DFA A Q) (n : Nat) (s t : Q) :=
  ∃ w : List A, w.length = n ∧ M.evalFrom s w = t
private def comp {Q : Type*} (R S : Q → Q → Prop) (s t : Q) := ∃ u, R s u ∧ S u t

private theorem plus {A Q : Type*} (M : DFA A Q) (n k : Nat) :
    comp (reach M n) (reach M k) = reach M (n+k) := by
  funext s t; apply propext; constructor
  · rintro ⟨u,⟨v,hv,ev⟩,⟨w,hw,ew⟩⟩
    exact ⟨v++w,by simp [hv,hw],by rw [DFA.evalFrom_of_append,ev,ew]⟩
  · rintro ⟨w,hw,ew⟩; refine ⟨_,⟨w.take n,by simp [hw],rfl⟩,w.drop n,by simp [hw],?_⟩
    rwa [←DFA.evalFrom_of_append,List.take_append_drop]

/-- **Square-length clock on a deterministic automaton.**
Store the current state and two relations. At length $n$ they stand for paths of lengths
$n^2$ and $2n+1$. Append the odd-length relation to the square and add two literal steps
to the odd relation. Accept if the square-length relation can lead to an original final
state. The clock uses relations on states, not the prefix length as an unbounded counter.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 9(a), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This construction
solves the requested closure exercise. -/
@[no_expose] def machine {A Q : Type*} (M : DFA A Q) :
    DFA A (Q × (Q → Q → Prop) × (Q → Q → Prop)) where
  start := (M.start,reach M 0,reach M 1)
  step p a := (M.step p.1 a,comp p.2.1 p.2.2,comp p.2.2 (reach M 2))
  accept := {p | ∃ q ∈ M.accept, p.2.1 p.1 q}

private theorem clock {A Q : Type*} (M : DFA A Q) (w : List A) :
    (machine M).eval w = (M.eval w,reach M (w.length^2),reach M (2*w.length+1)) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton,ih,DFA.eval_append_singleton]; simp only [machine,plus]
    simp only [List.length_append,List.length_singleton]; ring_nf

/-- **A regular language stays regular under the square-suffix test.**
For any regular language $L$, keep the prefixes $x$ admitting at least one suffix $y$ with
length $|x|^2$ and $xy$ in $L$. This is a regular language, with a finite-state witness
when the original state type is finite. The empty prefix is kept precisely when the empty
word is in $L$; the suffix is existential, not a repetition of $x$.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 9(a), p. 20,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for regularity; the exact-length clock proof is supplied here. -/
theorem language {A : Type*} {L : Language A} (h : L.IsRegular) :
    Language.IsRegular {x | ∃ y : List A, y.length = x.length^2 ∧ x++y ∈ L} := by
  classical
  obtain ⟨Q,_,M,rfl⟩ := h
  refine ⟨_,inferInstance,machine M,?_⟩; ext x
  change (∃ q ∈ M.accept, ((machine M).eval x).2.1 ((machine M).eval x).1 q) ↔ _
  rw [clock]; constructor
  · rintro ⟨q,hq,y,hy,ey⟩; refine ⟨y,hy,?_⟩
    change M.evalFrom M.start (x++y) ∈ M.accept
    rw [DFA.evalFrom_of_append]; exact ey ▸ hq
  · rintro ⟨y,hy,ok⟩; refine ⟨M.eval (x++y),ok,y,hy,?_⟩; exact (M.evalFrom_of_append _ _ _).symm

end SquareSuffix
