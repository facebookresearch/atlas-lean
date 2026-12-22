/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-! # Breadth-first simulation as a FIFO computation queue -/

@[expose] public section
namespace FifoGenerations

/-- **One FIFO step on a list of configurations.**
An empty queue stays empty. Otherwise pop its oldest entry and enqueue all children at the
back. Children are in the given order, even if the same configuration occurs more than once.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §9.4, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the queue
update in the text's breadth-first simulation. -/
def pop {X : Type*} (children : X → List X) : List X → List X
  | [] => []
  | x :: xs => xs ++ children x

/-- **The frontier at a specified depth.**
Starting from a list of roots, replace every entry by its child list once per generation.
A leaf contributes no child to the next level. The frontier is a list of occurrences, not
a visited set, so it does not identify paths that have met.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §9.4, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This sequence
records complete generations of the computation tree. -/
def level {X : Type*} (children : X → List X) : Nat → List X → List X
  | 0,roots => roots
  | n+1,roots => level children n (roots.flatMap children)

private theorem phase {X} (f : X → List X) (old rest : List X) :
    (pop f)^[old.length] (old ++ rest) = rest ++ old.flatMap f := by
  induction old generalizing rest with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    simpa [pop,List.append_assoc] using ih (rest ++ f x)

private def ticks {X} (f : X → List X) : Nat → List X → Nat
  | 0,_ => 0
  | n+1,roots => roots.length + ticks f n (roots.flatMap f)

/-- **FIFO pops process exactly one complete generation at a time.**
After popping each of $m$ old entries, any waiting suffix remains ahead of the children of
those $m$ entries. Repeating this phase $n$ times from a root list gives exactly the depth-$n$
frontier. The total number of pops adds the frontier sizes for depths zero through $n-1$.
These are queue pops; the cost of moving encoded tape cells is not asserted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §9.4, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The generation
order implements the source algorithm; the exact pop count is proved here. -/
theorem trace {X : Type*} (f : X → List X) (n : Nat) (roots : List X) :
    (∀ old rest : List X, (pop f)^[old.length] (old ++ rest) = rest ++ old.flatMap f) ∧
    (pop f)^[((List.range n).map (fun j => (level f j roots).length)).sum] roots =
      level f n roots := by
  have sim (d : Nat) (rs : List X) : (pop f)^[ticks f d rs] rs = level f d rs := by
    induction d generalizing rs with
    | zero => rfl
    | succ d ih =>
      have step : (pop f)^[rs.length] rs = rs.flatMap f := by simpa using phase f rs []
      rw [ticks,Nat.add_comm,Function.iterate_add_apply,step]
      simpa [level] using ih (rs.flatMap f)
  have counts (d : Nat) (rs : List X) :
      ticks f d rs = ((List.range d).map (fun j => (level f j rs).length)).sum := by
    induction d generalizing rs with
    | zero => rfl
    | succ d ih => rw [ticks,ih,List.range_succ_eq_map]; simp [level,List.map_map,Function.comp_def]
  refine ⟨phase f,?_⟩
  simpa only [counts] using sim n roots

/-- **Exact frontier membership and branching-factor size bound.**
Suppose every configuration has at most $r$ children. Then a configuration belongs to the
$n$th frontier precisely when a path of $n$ child choices from a root ends there, and the
frontier contains at most $m r^n$ occurrences for $m$ roots. The empty root list and zero
branching are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §9.4, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source counts
bounded-branching possibilities; the ordered-list proof is supplied here. -/
theorem frontier {X : Type*} (f : X → List X) (n r : Nat) (roots : List X)
    (hb : ∀ x, (f x).length ≤ r) :
    (∀ y, y ∈ level f n roots ↔ ∃ p : Fin (n+1) → X, p 0 ∈ roots ∧ p (Fin.last n) = y ∧
      ∀ i : Fin n, p i.succ ∈ f (p i.castSucc)) ∧ (level f n roots).length ≤ roots.length*r^n := by
  induction n generalizing roots with
  | zero =>
    simp only [level,Fin.last_zero,IsEmpty.forall_iff,and_true,pow_zero,mul_one,le_refl,and_true]
    intro y; exact ⟨fun h => ⟨fun _ => y,h,rfl⟩,fun ⟨p,h,e⟩ => e ▸ h⟩
  | succ n ih =>
    obtain ⟨paths,size⟩ := ih (roots.flatMap f)
    constructor
    · intro y; rw [level,paths]; constructor
      · rintro ⟨p,h,e,steps⟩; obtain ⟨x,hx,edge⟩ := List.mem_flatMap.mp h
        refine ⟨Fin.cons x p,hx,e,?_⟩
        intro i; cases i using Fin.cases with
        | zero => exact edge
        | succ i => exact steps i
      · rintro ⟨p,h,e,steps⟩; exact ⟨fun i => p i.succ,List.mem_flatMap.mpr ⟨p 0,h,steps 0⟩,
          e,fun i => steps i.succ⟩
    · have cap : (roots.flatMap f).length ≤ roots.length*r := by
        clear paths size
        induction roots with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
          exact Nat.add_le_add (hb x) ih |>.trans (by omega)
      exact size.trans (by rw [Nat.pow_succ]; nlinarith [Nat.mul_le_mul_right (r^n) cap])

end FifoGenerations
