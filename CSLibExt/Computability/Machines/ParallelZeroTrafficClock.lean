/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Minimal
import Mathlib.Tactic

/-! # Parallel completion time of stable left-moving zeroes -/

@[expose] public section
namespace TrafficClock

/-- **One tape tick gives each zero at most one move into an initially vacant cell.**
The ordered list gives the counts of preceding ones, with $p$ the previous zero's
count (zero at the left boundary). Equal neighboring counts mean adjacent zeroes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, sorting binary words, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
supplies binary words to sort. Defined here. -/
inductive Tick : Nat → List Nat → List Nat → Prop where
  | nil (p) : Tick p [] []
  | stay {p x s t} : Tick x s t → Tick p (x::s) (x::t)
  | move {p x s t} : p<x → Tick x s t → Tick p (x::s) ((x-1)::t)

/-- **The eager tick moves every presently eligible zero.**
Newly vacated sites do not enable a second move in the same tick.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, sorting binary words, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise gives
a binary sorting problem. Defined here. -/
def eager (p : Nat) : List Nat → List Nat
  | [] => [] | x::s => (if p<x then x-1 else x)::eager x s

/-- **The completion clock includes both the current displacement and the previous queue.**
A zero with no preceding one is already settled. Otherwise it finishes no sooner than
its own displacement or the preceding positive clock plus one.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, sorting binary words, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
supplies the two-symbol setting. Defined here. -/
def clock (c : Nat) : List Nat → Nat
  | [] => c | x::s => clock (if x=0 then 0 else max x (c+1)) s

/-- **The left-to-right clock is the least number of parallel ticks needed for sorting.**
Counts must be nondecreasing, as they are for the ranks of successive zeroes in a
binary tape. Sorted means every count is zero. The eager schedule reaches the target
in exactly the computed time; no choice of disjoint eligible swaps can finish sooner.
The empty tape and a tape with no inversions require zero ticks.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 11, sorting binary words, pp. 10–11,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
supplies binary sorting, not this synchronous clock. Proved here. -/
theorem minimum (s : List Nat) (sorted : (0 :: s).Pairwise (· ≤ ·)) :
    let done' := fun t : List Nat => ∀ x ∈ t,x=0
    let legal := fun a b => Tick 0 a b
    IsLeast {n | ∃ t,Relation.ReflTransGen (fun (a b : Nat × List Nat) =>
      b.1=a.1+1 ∧ legal a.2 b.2) (0,s) (n,t) ∧ done' t} (clock 0 s) ∧
    done' ((eager 0)^[clock 0 s] s) := by
  intro done' legal
  have eqZero (p c : Nat) (w : List Nat) (ord : (p::w).Pairwise (·≤·)) (pc : p≤c) (zc : p=0 ↔ c=0) :
      clock c w=0 ↔ c=0 ∧ done' w := by
    induction w generalizing p c with
    | nil => simp [clock,done']
    | cons x xs ih =>
      have px := (List.pairwise_cons.mp ord).1 x (by simp)
      have tail := (List.pairwise_cons.mp ord).2
      by_cases xz : x=0
      · subst x; have pz : p=0 := by omega
        simp [clock,(ih 0 0 tail le_rfl Iff.rfl),done',zc.1 pz]
      · let d := max x (c+1); have xd : x≤d := le_max_left ..; have dz : d≠0 := by omega
        rw [clock,ite_eq_right xz,ih x d tail xd (by simp [xz,dz])]; simp [done',xz,dz]
  have dec (p c : Nat) (w : List Nat) (ord : (p::w).Pairwise (·≤·)) (pc : p≤c) (zc : p=0 ↔ c=0) :
      clock (c-1) (eager p w)=clock c w-1 := by
    induction w generalizing p c with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord; have px := head x (by simp)
      simp only [eager,clock]; generalize e : (if x=0 then 0 else max x (c+1))=d
      have xd : x≤d := by split_ifs at e <;> omega
      have zero : x=0 ↔ d=0 := by split_ifs at e <;> omega
      rw [←ih x d tail xd zero]; congr 1; split_ifs at * <;> omega
  have tick (p) (w : List Nat) : Tick p w (eager p w) := by
    induction w generalizing p with | nil => exact .nil _ | cons x xs ih =>
      by_cases e : p<x
      · simpa [eager,e] using Tick.move e (ih x)
      · simpa [eager,e] using Tick.stay (p:=p) (ih x)
  have nextOrd {p w t} (tr : Tick p w t) (ord : (p::w).Pairwise (·≤·)) (q : Nat)
      (qp : q≤p) : (q::t).Pairwise (·≤·) := by
    induction tr generalizing q with
    | nil => simp
    | @stay p x s t h ih =>
      have px := (List.pairwise_cons.mp ord).1 x (by simp)
      have res := ih (List.pairwise_cons.mp ord).2 x le_rfl
      refine List.pairwise_cons.mpr ⟨?_,res⟩; intro z zm; rcases List.mem_cons.mp zm with rfl|m
      · omega
      · exact qp.trans (px.trans ((List.pairwise_cons.mp res).1 _ m))
    | @move p x s t lt h ih =>
      have res := ih (List.pairwise_cons.mp ord).2 (x-1) (by omega)
      refine List.pairwise_cons.mpr ⟨?_,res⟩; intro z zm; rcases List.mem_cons.mp zm with rfl|m
      · omega
      · have a := (List.pairwise_cons.mp res).1 _ m; omega
  have cost {p w t} (tr : Tick p w t) (d c : Nat) (le : c≤d+1) (pc : p≤c) (zc : p=0 ↔ c=0) :
      clock c w≤clock d t+1 := by
    induction tr generalizing d c with
    | nil => exact le
    | stay h ih => simp only [clock]; apply ih <;> split_ifs <;> omega
    | move lt h ih => simp only [clock]; apply ih <;> split_ifs <;> omega
  have round (w) (ord : (0::w).Pairwise (·≤·)) (t : Nat) :
      clock 0 ((eager 0)^[t] w)=clock 0 w-t := by
    induction t generalizing w with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply,ih _ (nextOrd (tick _ _) ord 0 le_rfl)]
                   have e := dec 0 0 w ord le_rfl Iff.rfl; simp at e; omega
  have safe (w) (ord : (0::w).Pairwise (·≤·)) (t : Nat) :
      (0::((eager 0)^[t] w)).Pairwise (·≤·) := by
    induction t generalizing w with | zero => exact ord | succ t ih =>
      rw [Function.iterate_succ_apply]; exact ih _ (nextOrd (tick _ _) ord 0 le_rfl)
  have walk (d : Nat) :
      Relation.ReflTransGen (fun (a b : Nat × List Nat) => b.1=a.1+1 ∧ legal a.2 b.2)
      (0,s) (d,(eager 0)^[d] s) := by
    induction d with | zero => exact .refl | succ d ih =>
      exact ih.tail ⟨rfl,by rw [Function.iterate_succ_apply']; exact tick _ _⟩
  have lower {v : Nat × List Nat} (path : Relation.ReflTransGen
      (fun (a b : Nat × List Nat) => b.1=a.1+1 ∧ legal a.2 b.2) (0,s) v) :
      clock 0 s≤v.1+clock 0 v.2 := by
    induction path with
    | refl => simp
    | tail _ e ih => have c := cost e.2 0 0 (by decide) le_rfl Iff.rfl; omega
  have endOrd := safe s sorted (clock 0 s); have zero := round s sorted (clock 0 s)
  have end' := ((eqZero 0 0 _ endOrd le_rfl Iff.rfl).1 (by omega)).2
  refine ⟨⟨⟨_,walk _,end'⟩,?_⟩,end'⟩; rintro n ⟨t,h,ok⟩
  have lastZero (v : List Nat) (clean : done' v) : clock 0 v=0 := by
    induction v with
    | nil => rfl
    | cons x xs ih => have xz := clean x (by simp); subst x; simp only [clock,ite_true]
                      exact ih (fun a m => clean a (List.mem_cons_of_mem _ m))
  have b := lower h; change clock 0 s≤n+clock 0 t at b
  rw [lastZero t ok,Nat.add_zero] at b; exact b

end TrafficClock
