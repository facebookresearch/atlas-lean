/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! # A two-phase tape simulation with no stationary physical transitions -/

@[expose] public section
namespace RightBounce

/-- **Simulated instruction directions.**
On a semi-infinite tape a left move from cell zero fails. The stationary option writes the
scanned symbol's replacement without moving the head; right moves are always permitted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source permits
these three motions in the machine being simulated. -/
inductive Dir where | left | stay | right deriving DecidableEq, Repr

/-- **One simulated transition.**
A configuration records control, head position and all tape cells. The table reads the
scanned cell and returns a new control, a replacement symbol and a direction. Missing
instructions stop; illegal left motion also has no successor.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The operational
convention specifies which finite computations are compared. -/
def step {Q A : Type*} (δ : Q → A → Option (Q × A × Dir)) (x : Q × Nat × (Nat → A)) :
    Option (Q × Nat × (Nat → A)) := do
  let (q,b,d) ← δ x.1 (x.2.2 x.2.1)
  let u := Function.update x.2.2 x.2.1 b
  match d with
  | .left => if x.2.1 = 0 then none else some (q,x.2.1-1,u)
  | .stay => some (q,x.2.1,u)
  | .right => some (q,x.2.1+1,u)

/-- **The moving-only physical transition.**
The extra control bit marks an outstanding return to the left. A stationary source
instruction writes and moves right in normal phase, then the return phase leaves the
neighbor untouched and moves left. Original left and right instructions take one step.
The return phase at zero has no successor; it is never entered there by the simulation.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
two-phase state-doubling construction of the displayed table. -/
def physical {Q A : Type*} (δ : Q → A → Option (Q × A × Dir))
    (x : (Q × Bool) × Nat × (Nat → A)) : Option ((Q × Bool) × Nat × (Nat → A)) :=
  if x.1.2 then if x.2.1 = 0 then none else some ((x.1.1,false),x.2.1-1,x.2.2)
  else do
    let (q,b,d) ← δ x.1.1 (x.2.2 x.2.1)
    let u := Function.update x.2.2 x.2.1 b
    match d with
    | .left => if x.2.1 = 0 then none else some ((q,false),x.2.1-1,u)
    | .stay => some ((q,true),x.2.1+1,u)
    | .right => some ((q,false),x.2.1+1,u)

private def normal {Q A : Type*} (x : Q × Nat × (Nat → A)) := ((x.1,false),x.2)
private def cost {Q A : Type*} (δ : Q → A → Option (Q × A × Dir)) (x : Q × Nat × (Nat → A)) :=
  match δ x.1 (x.2.2 x.2.1) with | some (_,_,.stay) => 2 | _ => 1

/-- **Run a partial transition for exactly the given number of steps.**
Zero steps retain the starting state. Positive fuel requires a successor for every tick;
if one is missing, there is no output configuration for that fuel.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This finite-run
convention is used here to compare the two transition tables. -/
def run {X : Type*} (f : X → Option X) : Nat → X → Option X
  | 0,x => some x
  | t+1,x => (f x).bind (run f t)

private theorem block {Q A : Type*} (δ : Q → A → Option (Q × A × Dir)) (x y : Q × Nat × (Nat → A))
    (h : step δ x = some y) : run (physical δ) (cost δ x) (normal x) = some (normal y) := by
  obtain ⟨q,i,t⟩ := x; cases e : δ q (t i) with
  | none => simp [step,e] at h
  | some p => obtain ⟨q',a,d⟩ := p; cases d <;> cases i <;> simp [step,e] at h <;>
              subst y <;> simp [physical,run,normal,cost,e]

private theorem cat {X : Type*} (f : X → Option X) (n m : Nat) (x y : X)
    (h : run f n x = some y) : run f (n+m) x = run f m y := by
  induction n generalizing x with
  | zero => cases h; simp
  | succ n ih => cases e : f x with
    | none => simp [run,e] at h
    | some z => rw [Nat.succ_add,run,e]; exact ih z (by simpa [run,e] using h)

/-- **Exact finite-run simulation with unchanged output tape and head.**
Take a list of pre-transition configurations, a last configuration, and a partial source
table. If each listed configuration steps to the next (or to the last at the end), the
moving-only machine runs from the first normal configuration to the last normal one in
exactly the list length plus the number of stationary instructions executed. For an empty
list both endpoints are the last state. Equality includes every tape cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.4, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
the bounce; the exact clock and tape agreement are proved here. -/
theorem simulate {Q A : Type*} (δ : Q → A → Option (Q × A × Dir))
    (xs : List (Q × Nat × (Nat → A))) (last : Q × Nat × (Nat → A))
    (legal : List.IsChain (fun x y => step δ x = some y) (xs ++ [last])) :
    run (physical δ) (xs.length + (xs.filter (fun x =>
      match δ x.1 (x.2.2 x.2.1) with | some (_,_,.stay) => true | _ => false)).length)
      (((xs.headD last).1,false),(xs.headD last).2) = some ((last.1,false),last.2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have chain := List.isChain_cons.mp legal
    have hs : step δ x = some (xs.headD last) := by
      cases xs with
      | nil => exact chain.1 last rfl
      | cons y ys => exact chain.1 y rfl
    have hb := block δ x _ hs
    specialize ih chain.2
    let choose := fun x : Q × Nat × (Nat → A) =>
      match δ x.1 (x.2.2 x.2.1) with | some (_,_,.stay) => true | _ => false
    have eq : (x::xs).length + ((x::xs).filter choose).length =
        cost δ x + (xs.length + (xs.filter choose).length) := by
      cases e : δ x.1 (x.2.2 x.2.1) with
      | none => simp [choose,cost,e]; omega
      | some p => obtain ⟨q,a,d⟩ := p; cases d <;> simp [choose,cost,e] <;> omega
    change run _ ((x::xs).length + ((x::xs).filter choose).length) (normal x) = _
    rw [eq,cat _ _ _ _ _ hb]; exact ih

end RightBounce
