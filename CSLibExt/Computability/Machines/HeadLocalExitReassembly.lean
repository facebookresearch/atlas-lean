/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Reassembling a head motion from per-address departure queues -/

@[expose] public section
namespace HeadQueues

/-- **Move by one cell on a two-sided tape.**
True is a right move, false a left move. Control and tape symbols have been projected out.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, Turing-machine configurations and moves, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the signed
unit displacement of a single tape head. -/
def step (i : Int) (b : Bool) := if b then i+1 else i-1

/-- **Prepend the per-cell departures of a trace to an arbitrary remaining journal.**
A cell's queue is chronological, so the earliest step is prepended to its own cell's
queue after recording the tail. No global timestamps are stored.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, Turing-machine configurations and moves, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This local
representation is derived here for the head-motion projection. -/
def record (i : Int) : List Bool → (Int → List Bool) → (Int → List Bool)
  | [],q => q
  | b::w,q => let t := record (step i b) w q; Function.update t i (b::t i)

/-- **Consume a specified number of head moves from the queues, failing on an empty current cell.**
Only the current address determines which queue is read next. Success returns the global
move word and all residual queues, including any unused data at unvisited cells.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, Turing-machine configurations and moves, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This inverts the
local representation for a specified starting cell and horizon. -/
def readMoves : Nat → Int → (Int → List Bool) → Option (List Bool × (Int → List Bool))
  | 0,_,q => some ([],q)
  | n+1,i,q => match q i with
    | [] => none
    | b::bs => (readMoves n (step i b) (Function.update q i bs)).map (fun (w,r) => (b::w,r))

/-- **Replay recovers the unique interleaving at a specified start and horizon.**
Replay returns a word and residual journal exactly when the word has the requested length
and recording it on those residual queues reconstructs the input. Thus complete valid
logs cannot present two different global motion traces of the same length. This certifies
chronological order, not just net displacement or cell visit counts.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, Turing-machine configurations and moves, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
a head's sequential moves. The exact residual-queue inverse is proved here for local logs of
the projected execution. -/
theorem inverse (n : Nat) (i : Int) (q r : Int → List Bool) (w : List Bool) :
    readMoves n i q=some (w,r) ↔ w.length=n ∧ q=record i w r := by
  induction n generalizing i q w with
  | zero => cases w <;> simp [readMoves,record,eq_comm]
  | succ n ih =>
    cases w with
    | nil => cases e : q i <;> simp [readMoves,e]
    | cons b w =>
      constructor
      · intro h; cases e : q i with
        | nil => simp [readMoves,e] at h
        | cons a xs =>
          obtain ⟨⟨u,t⟩,hu,eq⟩ := Option.map_eq_some_iff.mp (show
            (readMoves n (step i a) (Function.update q i xs)).map (fun (v,t) => (a::v,t))=
              some (b::w,r) by simpa [readMoves,e] using h)
          obtain ⟨rfl,rfl,rfl⟩ : a=b ∧ u=w ∧ t=r := by simpa [and_assoc] using eq
          obtain ⟨len,rec⟩ := (ih ..).1 hu
          refine ⟨by simp [len],?_⟩; funext j; by_cases hj : j=i
          · subst j; have := congrFun rec i; simp [record,e] at *; grind
          · have := congrFun rec j; simpa [record,Function.update_of_ne hj] using this
      · rintro ⟨len,rfl⟩; have sz : w.length=n := by simpa using len
        have hu := (ih (step i b) (record (step i b) w r) w).2 ⟨sz,rfl⟩
        simp [record,readMoves,Function.update_idem,hu]

end HeadQueues
