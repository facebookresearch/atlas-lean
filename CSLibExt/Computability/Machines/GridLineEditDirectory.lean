/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Coordinate transport for whole-line edits on an integer grid -/

@[expose] public section
namespace GridEdit

/-- **Edit a line in either coordinate of a square-grid tape.**
The Boolean selector is true for the first coordinate and false for the second; the other
coordinate is unchanged. Insert opens a blank line at the given index and shifts the upper
side by one. Erase discards that line and shifts the strictly upper side down by one.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, Exercise 3(b), pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This specifies the
insertion and deletion conventions used for both axes here. -/
inductive Edit where | insert (first : Bool) (atIndex : Int) | erase (first : Bool) (atIndex : Int)
  deriving DecidableEq, Repr

private def forward1 (ins : Bool) (k x : Int) : Option Int :=
  if ins then some (if x<k then x else x+1) else if x=k then none else some (if x<k then x else x-1)
private def backward1 (ins : Bool) (k x : Int) := forward1 (!ins) k x
private theorem inverse1 (ins : Bool) (k x y : Int) :
    forward1 ins k x = some y ↔ backward1 ins k y = some x := by
  cases ins <;> unfold backward1 forward1 <;> split_ifs <;> simp_all <;> omega


private def onAxis (b : Bool) (f : Int → Option Int) (p : Int × Int) :=
  if b then (f p.1).map (fun x => (x,p.2)) else (f p.2).map (fun y => (p.1,y))
private def trans (rev : Bool) (e : Edit) := match e with
  | .insert b k => onAxis b (forward1 (!rev) k)
  | .erase b k => onAxis b (forward1 rev k)
private theorem inverse (e : Edit) (p q : Int × Int) :
    trans false e p=some q ↔ trans true e q=some p := by
  obtain ⟨x,y⟩ := p; obtain ⟨z,w⟩ := q
  have one (ins : Bool) (k i j : Int) := inverse1 ins k i j
  cases e with
  | insert b k => cases b <;> simp [trans,onAxis,Option.map_eq_some_iff] <;>
      grind [one true k x z,one true k y w,backward1]
  | erase b k => cases b <;> simp [trans,onAxis,Option.map_eq_some_iff] <;>
      grind [one false k x z,one false k y w,backward1]

/-- **Update a sparse directory of cell records in their original order.**
Only records on an erased line are dropped. Insertion does not create explicit blank
records. The format even admits duplicate keys: for a read, the first matching record wins.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, Exercise 3(b), pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the local
finite-directory implementation of the exercise's grid operation. -/
@[no_expose] def update {A : Type*} (e : Edit) (l : List ((Int × Int) × A)) :=
  l.filterMap fun (p,a) => (trans false e p).map (fun q => (q,a))

/-- **Read from the pre-edit grid by undoing coordinate translations.**
Process edits in reverse chronological order. A newly inserted line has no source cell, so
an unsuccessful inverse translation gives a blank. Deletion has an inverse coordinate for
every remaining location, but does not recreate the overwritten tape contents.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, Exercise 3(b), pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The backward
coordinate calculation is provided here to verify the directory. -/
@[no_expose] def origin : List Edit → Int × Int → Option (Int × Int)
  | [],q => some q
  | e::es,q => (trans true e q).bind (origin es)

/-- **Every sparse lookup after line editing agrees with its backwards-translated lookup.**
Fold the edits over initial records in chronological order. For every queried coordinate,
either there is no original address, or the first matching original value is exactly the
post-edit answer. The list never grows. This is a tape storage invariant, not a complete
Turing-machine construction or an estimate for its running time.

Source: J. Erickson, Models of Computation, Fall 2014 lecture, compilation updated 28 December
2018, Lecture 8, Exercise 3(b), pp. 7–8,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for simulation. The finite record realization proves the line-edit part while explicitly
keeping erased and previously blank cells distinct at translation time. -/
theorem lookup {A : Type*} (es : List Edit) (l : List ((Int × Int) × A)) :
    let get := fun (t : List ((Int × Int) × A)) q => t.lookup q
    (∀ q, get (es.foldl (fun a e => update e a) l) q = (origin es.reverse q).bind (get l)) ∧
    (es.foldl (fun a e => update e a) l).length ≤ l.length := by
  intro get
  have one (e : Edit) (t : List ((Int × Int) × A)) (q : Int × Int) :
      get (update e t) q = (trans true e q).bind (get t) := by
    induction t with
    | nil => cases trans true e q <;> rfl
    | cons a t ih =>
      obtain ⟨p,a⟩ := a
      have inv := inverse e p q
      have cons : update e ((p,a)::t) = match trans false e p with
        | none => update e t | some v => (v,a)::update e t := by
        cases h : trans false e p <;> simp [update,h]
      have fetch (k j : Int × Int) (v : A) (s : List ((Int × Int) × A)) :
          get ((k,v)::s) j = if j=k then some v else get s j := by
        by_cases h : j=k
        · subst j; simp [get]
        · have no : (j == k)=false := beq_eq_false_iff_ne.mpr h; simp [get,List.lookup,h,no]
      rw [cons]; cases m : trans false e p with
      | none =>
        cases n : trans true e q with
        | none => simpa [n] using ih
        | some x => have ne : x ≠ p := by simpa [m,n] using inv.symm
                    simpa [n,fetch,ne] using ih
      | some y =>
        cases n : trans true e q with
        | none => have ne : q ≠ y := by intro h; subst y; simp [m,n] at inv
                  simpa [fetch,ne,n] using ih
        | some x =>
          have eq : y=q ↔ x=p := by simpa [m,n] using inv
          by_cases h : q=y
          · have k := eq.mp h.symm; simp [fetch,h,k]
          · have k : x ≠ p := fun v => h (eq.mpr v).symm
            simpa [fetch,h,k,n] using ih
  have rev (u v : List Edit) (q : Int × Int) : origin (u++v) q=(origin u q).bind (origin v) := by
    induction u generalizing q with
    | nil => rfl
    | cons e es ih => simp [origin,ih,Option.bind_assoc]
  induction es generalizing l with
  | nil => simp [origin,get]
  | cons e es ih =>
    obtain ⟨h,g⟩ := ih (update e l)
    refine ⟨?_,g.trans (List.length_filterMap_le ..)⟩; intro q
    simp only [List.foldl_cons,List.reverse_cons,rev,h,Option.bind_assoc]
    cases origin es.reverse q with | none => rfl | some p => simpa [origin] using one e l p

end GridEdit
