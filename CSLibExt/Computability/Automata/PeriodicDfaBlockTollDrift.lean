/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-! # Signed toll drift for repetitions of one deterministic input block -/

@[expose] public section
namespace BlockDrift
open Function

/-- **The run toll is the sum of the signed charges on its successive letter transitions.**
The empty word has no toll. Different visits to the same transition are charged separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic runs on words. Defined here. -/
def toll {A Q : Type*} (M : DFA A Q) (fee : Q → A → Int) : Q → List A → Int
  | _,[] => 0 | q,a::s => fee q a+toll M fee (M.step q a) s

/-- **A block stream concatenates the same finite word the requested number of times.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the input words of a deterministic run. Defined here. -/
def blocks {A : Type*} (w : List A) : Nat → List A
  | 0 => [] | n+1 => w++blocks w n

/-- **After a common transient the endpoint repeats and the toll has a fixed drift per period.**
For $N$ states, taking $N$ initial blocks and a common period of $N!$ works at every
start. Each complete period then adds the toll of a single period from the post-transient
state. Remaining blocks run from that same state. These are uniform bounds, not claims
of minimality, and tolls can be negative.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
deterministic word runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
deterministic evaluation. Proved here. -/
theorem drift {A Q : Type*} [Fintype Q] (M : DFA A Q) (fee : Q → A → Int) (w : List A) :
    let N := Fintype.card Q
    let P := N.factorial
    ∀ q c r,let y := M.evalFrom q (blocks w N)
      M.evalFrom q (blocks w (N+c*P+r))=M.evalFrom y (blocks w r) ∧
      toll M fee q (blocks w (N+c*P+r))=toll M fee q (blocks w N)+
        (c:Int)*toll M fee y (blocks w P)+toll M fee y (blocks w r) := by
  intro N P q c r y
  let f (x : Q) := M.evalFrom x w
  have append (v u : List A) (x : Q) : toll M fee x (v++u)=
      toll M fee x v+toll M fee (M.evalFrom x v) u := by
    induction v generalizing x <;> simp_all [toll,DFA.evalFrom_cons,add_assoc]
  have concat (a b : Nat) : blocks w (a+b)=blocks w a++blocks w b := by
    induction a with
    | zero => simp [blocks]
    | succ a ih => rw [Nat.succ_add,blocks,ih,blocks,List.append_assoc]
  have state (x : Q) (j : Nat) : M.evalFrom x (blocks w j)=f^[j] x := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih => rw [blocks,DFA.evalFrom_of_append,ih,iterate_succ_apply]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N+1) => f^[i.val] q)
    (by simp [N])
  have loop (i j : Fin (N+1)) (lt : i<j) (eq : f^[i.val] q=f^[j.val] q) : IsPeriodicPt f P y := by
    have cycle : IsPeriodicPt f (j.val-i.val) (f^[i.val] q) := by
      change f^[j.val-i.val] (f^[i.val] q)=_; rw [←iterate_add_apply,Nat.sub_add_cancel lt.le,eq]
    have e : y=f^[N-i.val] (f^[i.val] q) := by
      change M.evalFrom q (blocks w N)=_; rw [state,←iterate_add_apply]; congr 1; omega
    rw [e]; apply IsPeriodicPt.apply_iterate; apply isPeriodicPt_factorial_card_of_mem_periodicPts
    exact mk_mem_periodicPts (Nat.sub_pos_of_lt lt) cycle
  have period := (lt_or_gt_of_ne ne).elim (fun lt => loop i j lt eq) (fun lt => loop j i lt eq.symm)
  have endP : M.evalFrom y (blocks w P)=y := (state y P).trans period
  have step (n : Nat) : M.evalFrom y (blocks w (n*P))=y ∧ toll M fee y (blocks w (n*P))=
      (n:Int)*toll M fee y (blocks w P) := by
    induction n with
    | zero => simp [blocks,toll]
    | succ n ih => rw [Nat.succ_mul,concat,DFA.evalFrom_of_append,append,ih.1,ih.2,endP]
                   push_cast; ring_nf; simp
  have e : M.evalFrom q (blocks w N)=y := rfl
  rw [concat (N+c*P) r,concat N (c*P),DFA.evalFrom_of_append,DFA.evalFrom_of_append,
    append,append,e,(step c).1,(step c).2]
  simp [DFA.evalFrom_of_append,e,(step c).1]

end BlockDrift
