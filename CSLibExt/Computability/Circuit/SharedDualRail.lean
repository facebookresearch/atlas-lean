/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Polarity rails for a shared layered circuit -/

@[expose] public section
namespace DualRail

/-- **A layer operation referring to wires of the preceding layer by index.**
Return the conjunction or disjunction of a list of inputs, the negation of a single input,
or a copy. Empty conjunctions are true and empty disjunctions false. Indexed layers retain
sharing even when an index occurs many times.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 1, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These are the unbounded-fanin
operations of the exercise with a wire alias. -/
inductive Gate where | all (xs : List Nat) | any (xs : List Nat) | neg (x : Nat) | wire (x : Nat)
  deriving Repr, DecidableEq

private def eval (f : Nat → Bool) : Gate → Bool
  | .all xs => xs.all f | .any xs => xs.any f | .neg i => !f i | .wire i => f i
private def rail (f : Nat → Bool) (j : Nat) := if j%2=0 then f (j/2) else !f (j/2)
private def pos (i : Nat) := 2*i
private def neg (i : Nat) := 2*i+1

/-- **Materialize two negation-free instructions per source gate.**
Each gate is translated to a positive output followed by its complement. Negations swap
input indices instead of introducing gates. Conjunctions and disjunctions use the dual
operation on opposite rails. Wire references, including repeated ones, are not expanded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 1, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This implements the exercise's
twin-gate hint for one shared layer. -/
@[no_expose] def twins : Gate → List Gate
  | .all xs => [.all (xs.map pos),.any (xs.map neg)]
  | .any xs => [.any (xs.map pos),.all (xs.map neg)]
  | .neg i => [.wire (neg i),.wire (pos i)]
  | .wire i => [.wire (pos i),.wire (neg i)]

private def paired (xs : List Bool) := xs.flatMap fun b => [b,!b]
private theorem pair_eval (f : Nat → Bool) (g : Gate) :
    (twins g).map (eval (rail f)) = [eval f g,!eval f g] := by
  have p (i : Nat) : rail f (pos i) = f i := by simp [rail,pos]
  have m (i : Nat) : rail f (neg i) = !f i := by simp [rail,neg,Nat.add_div]
  have dm (xs : List Nat) : (xs.any fun x => !f x) = !xs.all f ∧
      (xs.all fun x => !f x) = !xs.any f := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => cases e : f x <;> simp [e,ih.1,ih.2]
  cases g with
  | all xs => simp [twins,eval,List.all_map,List.any_map,Function.comp_def,p,m,(dm xs).1]
  | any xs => simp [twins,eval,List.all_map,List.any_map,Function.comp_def,p,m,(dm xs).2]
  | neg i => simp [twins,eval,p,m]
  | wire i => simp [twins,eval,p,m]

private def get (xs : List Bool) (i : Nat) := xs[i]?.getD false
private def padded (xs : List Bool) (i : Nat) := xs[i]?.getD (decide (i%2=1))
private theorem index (xs : List Bool) (j : Nat) : padded (paired xs) j = rail (get xs) j := by
  induction xs generalizing j with
  | nil => apply Bool.eq_iff_iff.mpr; simp [padded,paired,rail,get]
  | cons b xs ih => cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j =>
        have m : (j+2)%2 = j%2 := by omega
        have d : (j+2)/2 = j/2+1 := by omega
        simpa only [padded,paired,rail,get,List.flatMap_cons,List.cons_append,List.nil_append,
          List.getElem?_cons_succ,m,d] using ih j

private def layers (read : List Bool → Nat → Bool) : List (List Gate) → List Bool → List Bool
  | [],xs => xs
  | gs::net,xs => layers read net (gs.map (eval (read xs)))

/-- **Evaluate a circuit with ordinary zero padding or polarity-sensitive padding.**
When the flag is false an out-of-range wire reads zero. When it is true, a missing odd
wire reads one since it is the complement of a missing ordinary input.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 1, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This makes the finite gate-array
convention explicit for the construction. -/
@[no_expose] def execute (rails : Bool) (net : List (List Gate)) (input : List Bool) :=
  layers (if rails then padded else get) net input

/-- **The compiled layers compute both polarities with exactly twice the gate slots.**
Starting from input bits and their complements, each compiled layer agrees with the original
and its complement. For absent input indices the original reads false, hence its rails read
false and true. The layer count is unchanged and the number of slots doubles, independent
of fanout; every output instruction is an AND, an OR, or an alias.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 13 exercises, Exercise 1, p. 252,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This verifies the size and depth
accounting for indexed layers, not a formula-tree expansion. -/
theorem compile_layers (net : List (List Gate)) (xs : List Bool) :
    let out := net.map (List.flatMap twins)
    execute true out (xs.flatMap fun b => [b,!b]) =
      (execute false net xs).flatMap (fun b => [b,!b]) ∧ out.length = net.length ∧
    out.flatten.length = 2*net.flatten.length ∧ ∀ i, Gate.neg i ∉ out.flatten := by
  intro out
  have sim (ns : List (List Gate)) (bs : List Bool) :
      layers padded (ns.map (List.flatMap twins)) (paired bs) = paired (layers get ns bs) := by
    induction ns generalizing bs with
    | nil => rfl
    | cons gs ns ih =>
      have layer (gs : List Gate) : (gs.flatMap twins).map (eval (padded (paired bs))) =
          paired (gs.map (eval (get bs))) := by
        induction gs with
        | nil => rfl
        | cons g gs jh =>
          rw [List.flatMap_cons,List.map_append,jh]
          have same : padded (paired bs) = rail (get bs) := funext (index bs)
          rw [same,pair_eval]; rfl
      simp only [List.map_cons,layers,layer,ih]
  have size (gs : List Gate) : (gs.flatMap twins).length = 2*gs.length := by
    induction gs with | nil => rfl | cons g gs ih => cases g <;> simp [twins,ih] <;> omega
  refine ⟨sim _ _,by simp [out],?_,?_⟩
  · dsimp [out]; induction net with | nil => rfl | cons gs net ih => simp [size,ih]; omega
  · intro i h; obtain ⟨gs,hgs,hm⟩ := List.mem_flatten.mp h
    obtain ⟨us,_,rfl⟩ := List.mem_map.mp hgs
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hm; cases g <;> simp [twins] at hg

end DualRail
