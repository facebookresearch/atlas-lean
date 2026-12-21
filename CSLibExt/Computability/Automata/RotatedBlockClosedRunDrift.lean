/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic

/-! # Rotating closed runs of a weighted deterministic word action -/

@[expose] public section
namespace ClosedRotate

/-- **A run accumulates the signed charges of its successive letter transitions.**
No reversibility or nonnegativity assumption is made on these transitions or their tolls.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes deterministic word runs. Defined here. -/
def toll {A Q : Type*} (M : DFA A Q) (fee : Q → A → Int) : Q → List A → Int
  | _,[] => 0 | q,a::s => fee q a+toll M fee (M.step q a) s

/-- **A repeated block is the concatenation of a specified number of copies of one word.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the deterministic word model. Defined here. -/
def block {A : Type*} (s : List A) : Nat → List A
  | 0 => [] | n+1 => s++block s n

/-- **Reading the cut prefix bijects the closed states of a block and its cyclic shift.**
Both state sets test closure after the same positive number of repetitions. The map also
preserves all other return-time tests, and preserves the signed run toll at each return.
On states outside the selected closed sets, reading the prefix need not be invertible.
The words may be empty and the state type need not be finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4; Lecture 4, Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
deterministic evaluation and cyclic shifts. Proved here. -/
theorem conjugacy {A Q : Type*} (M : DFA A Q) (fee : Q → A → Int) (u v : List A) (k : Nat) :
    let X := {q : Q // M.evalFrom q (block (u++v) (k+1))=q}
    let Y := {q : Q // M.evalFrom q (block (v++u) (k+1))=q}
    ∃ e : X ≃ Y,(∀ q,(e q).val=M.evalFrom q.val u) ∧ ∀ q n,
      (M.evalFrom q.val (block (u++v) n)=q.val ↔ M.evalFrom (e q).val (block (v++u) n)=(e q).val) ∧
      (M.evalFrom q.val (block (u++v) n)=q.val →
        toll M fee q.val (block (u++v) n)=toll M fee (e q).val (block (v++u) n)) := by
  intro X Y
  have slide (a b : List A) (n : Nat) : block (a++b) n++a=a++block (b++a) n := by
    induction n with
    | zero => simp [block]
    | succ n ih => simp only [block,List.append_assoc] at *; rw [ih]
  have back (a b : List A) (n : Nat) : block (a++b) (n+1)=block (a++b) n++a++b := by
    induction n with
    | zero => simp [block]
    | succ n ih => simp [block,List.append_assoc] at *; grind
  let f (q : Q) := M.evalFrom q u
  let g (q : Q) := M.evalFrom q (block (v++u) k++v)
  have intertwine (a b : List A) (q : Q) (n) :
      M.evalFrom (M.evalFrom q (block (a++b) n)) a=
        M.evalFrom (M.evalFrom q a) (block (b++a) n) := by
    rw [←DFA.evalFrom_of_append,slide,DFA.evalFrom_of_append]
  have left (q : X) : g (f q.val)=q.val := by
    change M.evalFrom (M.evalFrom q.val u) (block (v++u) k++v)=_
    rw [←DFA.evalFrom_of_append,←List.append_assoc,←slide,←back]; exact q.property
  have right (q : Y) : f (g q.val)=q.val := by
    change M.evalFrom (M.evalFrom q.val (block (v++u) k++v)) u=_
    rw [←DFA.evalFrom_of_append,←back]; exact q.property
  have commute (a : List A) (q : Q) (n h : Nat) : M.evalFrom (M.evalFrom q (block a n)) (block a h)=
      M.evalFrom (M.evalFrom q (block a h)) (block a n) := by
    have concat (s t : Nat) : block a (s+t)=block a s++block a t := by
      induction s with
      | zero => simp [block]
      | succ s ih => rw [Nat.succ_add,block,ih,block,List.append_assoc]
    rw [←DFA.evalFrom_of_append,←concat,Nat.add_comm,concat,DFA.evalFrom_of_append]
  let e : X ≃ Y := {
    toFun := fun q => ⟨f q.val,by rw [←intertwine,q.property]⟩
    invFun := fun q => ⟨g q.val,by
      dsimp [g]; rw [DFA.evalFrom_of_append,←intertwine,commute,
        show M.evalFrom q.val (block (v++u) (k+1))=q.val from q.property]⟩
    left_inv := fun q => Subtype.ext (left q)
    right_inv := fun q => Subtype.ext (right q) }
  have charge (a b : List A) (q : Q) : toll M fee q (a++b)=
      toll M fee q a+toll M fee (M.evalFrom q a) b := by
    induction a generalizing q <;> simp_all [toll,DFA.evalFrom_cons,add_assoc]
  refine ⟨e,fun _ => rfl,?_⟩; intro q n
  have h := intertwine u v q.val n
  change M.evalFrom (M.evalFrom q.val (block (u++v) n)) u=
    M.evalFrom (e q).val (block (v++u) n) at h
  constructor
  · constructor
    · intro z; rw [←h,z]; rfl
    · intro z; let p : X := ⟨M.evalFrom q.val (block (u++v) n),by rw [commute,q.property]⟩
      have eq : e p=e q := Subtype.ext (h.trans z); exact congrArg Subtype.val (e.injective eq)
  · intro z; have bill := congrArg (toll M fee q.val) (slide u v n)
    rw [charge,charge,z] at bill; change _=toll M fee (M.evalFrom q.val u) _; omega

end ClosedRotate
