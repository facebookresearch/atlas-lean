/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # Rewinding explicit verdicts to a boundary halt -/

@[expose] public section
namespace BoundaryVerdict

/-- **A semi-infinite single-tape configuration.**
The control, a natural head position and all tape cells specify the configuration. The
running transition table writes at the scanned position and moves by one, with false for
left and true for right. An illegal move left at zero crashes rather than giving a verdict.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This uses the
lecture's semi-infinite tape and separates crashes from rejection. -/
abbrev Config (Q A : Type*) := Q × Nat × (Nat → A)

/-- **One regular source step before a verdict.**
A state marked by either Boolean verdict has no ordinary successor. Otherwise the instruction
selects the next control, written letter and direction. A left move past cell zero has no
ordinary successor either, but a crash is never a successful source computation.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Explicit accept and
reject states are represented by the verdict map. -/
def step {Q A : Type*} (verdict : Q → Option Bool) (δ : Q → A → Q × A × Bool)
    (x : Config Q A) : Option (Config Q A) :=
  if (verdict x.1).isSome then none else
    let (q,a,r) := δ x.1 (x.2.2 x.2.1)
    let tape := Function.update x.2.2 x.2.1 a
    if r then some (q,x.2.1+1,tape) else if x.2.1 = 0 then none else some (q,x.2.1-1,tape)

/-- **One compiled tick with boundary termination.**
A running control follows its ordinary step. Once the source control carries a verdict,
each tick leaves the scanned letter unchanged and moves left. At zero, the attempted exit
returns the verdict and the whole unchanged tape. A crash in a running state stays separate
from either successful verdict.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the return
sweep of the source transformation with an explicit crash case. -/
def tick {Q A : Type*} (verdict : Q → Option Bool) (δ : Q → A → Q × A × Bool)
    (x : Config Q A) : Option (Sum (Bool × (Nat → A)) (Config Q A)) :=
  match verdict x.1 with
  | none => (step verdict δ x).map Sum.inr
  | some v => if x.2.1 = 0 then some (.inl (v,x.2.2)) else some (.inr (x.1,x.2.1-1,x.2.2))

/-- **Read the boundary verdict at an exact action count.**
A positive budget permits a tick. A verdict is returned only if that tick uses the last
unit of fuel; running configurations recur with one less. Neither crashing nor running out
of fuel reports a Boolean result.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Exact timing is a
convention of this finite-trace verification. -/
def observe {Q A : Type*} (v : Q → Option Bool) (δ : Q → A → Q × A × Bool) :
    Nat → Config Q A → Option (Bool × (Nat → A))
  | 0,_ => none
  | n+1,x =>
    match tick v δ x with
    | none => none
    | some (.inl result) => if n = 0 then some result else none
    | some (.inr y) => observe v δ n y

private theorem rewind {Q A} (v : Q → Option Bool) (δ : Q → A → Q × A × Bool)
    (q : Q) (t : Nat → A) (b : Bool) (h : v q = some b) (i n : Nat) :
    observe v δ n (q,i,t) = if n = i+1 then some (b,t) else none := by
  induction i generalizing n with
  | zero => cases n <;> simp [observe,tick,h]
  | succ i ih => cases n with
    | zero => simp [observe]
    | succ n => simp [observe,tick,h,ih]

/-- **Exact agreement of verdict and tape after a finite source run.**
Suppose $k$ ordinary source steps reach a control with verdict $b$ and head position $i$.
Starting at the same initial configuration, the compiled machine reports $b$ and the same
tape after $k+i+1$ ticks. No other budget of at least $k$ ticks reports a verdict. This
covers immediate acceptance or rejection and a terminal head already at the left edge.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
describes the sweep. Its exact budget and whole-tape preservation are proved here. -/
theorem simulate {Q A : Type*} (v : Q → Option Bool) (δ : Q → A → Q × A × Bool)
    (xs : List (Config Q A)) (last : Config Q A) (b : Bool)
    (legal : List.IsChain (fun x y => step v δ x = some y) (xs ++ [last]))
    (halt : v last.1 = some b) (n : Nat) :
    observe v δ (xs.length+n) (xs.headD last) =
      if n = last.2.1+1 then some (b,last.2.2) else none := by
  induction xs with
  | nil => simpa using rewind v δ last.1 last.2.2 b halt last.2.1 n
  | cons x xs ih =>
    have h := List.isChain_cons.mp legal
    have edge : step v δ x = some (xs.headD last) := by
      cases xs with
      | nil => exact h.1 last rfl
      | cons a tail => exact h.1 a rfl
    have normal : v x.1 = none := by
      cases e : v x.1 with
      | none => rfl
      | some r => simp [step,e] at edge
    rw [List.length_cons,Nat.succ_add,List.headD_cons,observe,tick,normal,edge]
    exact ih h.2

end BoundaryVerdict
