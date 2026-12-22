/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! # The five subsets in the Thompson parity example -/

@[expose] public section
namespace FiveParity

/-- **The five silent closures at the start and at consuming-arc targets.**
Give s index zero; indices 1 through 13 label a through m alphabetically. The five rows
represent the closures entered at s,k,c,f,i respectively. State m is the final state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
These are the listed closures, not an estimate of the whole powerset. -/
def row (q : Fin 5) : Finset (Fin 14) := match q.val with
  | 0 => {0,1,2,10,13}
  | 1 => {0,1,2,10,11,12,13}
  | 2 => {3,4,5,7,8}
  | 3 => {4,5,6,7,8}
  | _ => {0,1,2,10,9,12,13}

/-- **Silent successors of the fourteen labeled vertices.**
Vertex s has index 0 and the vertices a through m have indices 1 through 13 alphabetically.
The nonempty silent successor sets are s(0) → {a(1), m(13)}, a(1) → {b(2), j(10)},
c(3) → {d(4)}, d(4) → {e(5), g(7)}, f(6) → {g(7)}, g(7) → {d(4), h(8)}, i(9) → {l(12)},
k(11) → {l(12)}, l(12) → {m(13)} and m(13) → {s(0)}. Every other vertex (b, e, h, j) has
the empty set of silent successors. Real-letter arcs are handled separately.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
directions follow the example diagram. -/
def silent (i : Fin 14) : Finset (Fin 14) := match i.val with
  | 0 => {1,13} | 1 => {2,10} | 3 => {4} | 4 => {5,7} | 6 => {7} | 7 => {4,8}
  | 9 => {12} | 11 => {12} | 12 => {13} | 13 => {0} | _ => ∅

/-- **Starting vertex of a closure row.**
The five row labels refer respectively to s, k, c, f and i in the diagram.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
identifies the table labels with diagram vertices. -/
def seed (q : Fin 5) : Fin 14 := match q.val with
  | 0 => 0 | 1 => 11 | 2 => 3 | 3 => 6 | _ => 9
private def grow (s : Fin 14) : Nat → Finset (Fin 14)
  | 0 => {s}
  | n+1 => let S := grow s n; S ∪ S.biUnion silent

private theorem reached_silently (s t : Fin 14) (n : Nat) (h : t ∈ grow s n) :
    Relation.ReflTransGen (fun i j => j ∈ silent i) s t := by
  induction n generalizing t with
  | zero => have eq : t = s := Finset.mem_singleton.mp h; subst t; exact .refl
  | succ n ih =>
    rcases Finset.mem_union.mp h with old | via
    · exact ih _ old
    · obtain ⟨u,hu,ht⟩ := Finset.mem_biUnion.mp via; exact (ih _ hu).tail ht

/-- **The listed rows are the actual silent closures of the five seed states.**
For each seed, breadth-first expansion for five rounds reaches exactly its row. The result
is closed under every silent arc, and therefore contains all and only states reachable by
any finite silent path. This includes both silent cycles and the path of length zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
checks the example's closure table against the directed silent arcs. -/
theorem closures (q : Fin 5) (t : Fin 14) : t ∈ row q ↔
    Relation.ReflTransGen (fun i j => j ∈ silent i) (seed q) t := by
  have table : ∀ r : Fin 5, grow (seed r) 5 = row r := by decide
  have stable : ∀ (r : Fin 5) (i j : Fin 14), i ∈ row r → j ∈ silent i → j ∈ row r := by decide
  constructor
  · intro h; exact reached_silently _ _ 5 (by rwa [table])
  · intro h; induction h with
    | refl => exact (by decide : ∀ r, seed r ∈ row r) q
    | tail _ edge ih => exact stable q _ _ ih edge

/-- **Consume one genuine symbol and close its destinations.**
The letter `false` stands for 0 and `true` for 1. An arc contributes exactly when its source
belongs to the input set $S$; $S$ itself is not closed first. On 0 the result is the union of
row 1 (the closure of k) if j(10) is in $S$ and row 3 (the closure of f) if e(5) is in $S$.
On 1 it is the union of row 2 (the closure of c) if b(2) is in $S$ and row 4 (the closure
of i) if h(8) is in $S$. For example, the update of {s} on 0 is empty.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
four consuming arcs and the destination closures are taken from the example. -/
def update (S : Finset (Fin 14)) (b : Bool) : Finset (Fin 14) :=
  if b then (if 2 ∈ S then row 2 else ∅) ∪ (if 8 ∈ S then row 4 else ∅)
  else (if 10 ∈ S then row 1 else ∅) ∪ (if 5 ∈ S then row 3 else ∅)

private def tag (q : Fin 5) : Bool := decide (13 ∈ row q)

/-- **The reachable five-state transition table.**
Start at row s and accept precisely the rows containing m. From an accepting row, zero
goes to k and one goes to c; from the other two rows, zero goes to f and one goes to i.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
table is instantiated directly for the five reachable subsets. -/
@[no_expose] def machine : DFA Bool (Fin 5) where
  start := 0
  accept := {q | 13 ∈ row q}
  step q b := if 13 ∈ row q then (if b then 2 else 1) else (if b then 4 else 3)

private theorem one : ∀ q b, update (row q) b = row (machine.step q b) := by decide
private theorem toggle : ∀ q b, tag (machine.step q b) = (if b then !tag q else tag q) := by decide
private def entry (q : Fin 5) : List Bool := match q.val with
  | 0 => [] | 1 => [false] | 2 => [true] | 3 => [true,false] | _ => [true,true]

private theorem folds (w : List Bool) (q : Fin 5) : w.foldl update (row q) =
    row (machine.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih => rw [List.foldl_cons,one,DFA.evalFrom_cons,ih]

private theorem parity (w : List Bool) (q : Fin 5) : tag (machine.evalFrom q w) =
    (if w.count true % 2 = 0 then tag q else !tag q) := by
  induction w generalizing q with
  | nil => simp
  | cons b w ih =>
    rw [DFA.evalFrom_cons,ih,toggle]; cases b
    · simp
    · simp only [ite_true,List.count_cons_self,Bool.not_not]; split_ifs <;> simp_all <;> omega

/-- **Five reachable subsets collapse to exactly two continuation classes.**
Every reachable subset is a listed row and each listed row is reached. Two rows have the
same answer on every continuation precisely when both contain the original final state or
neither does. From the initial row the accepted words are exactly those with even one-count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
§4.6, pp. 8–9, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
verifies the five-to-two simplification and its parity semantics on every word. -/
theorem classification :
    (Set.range (fun w : List Bool => w.foldl update (row 0)) = Set.range row) ∧
    Function.Injective row ∧
    (∀ q r : Fin 5, machine.acceptsFrom q = machine.acceptsFrom r ↔ (13 ∈ row q ↔ 13 ∈ row r)) ∧
    ∀ w : List Bool, w ∈ machine.accepts ↔ w.count true % 2 = 0 := by
  have reached : ∀ q, machine.evalFrom 0 (entry q) = q := by decide
  refine ⟨?_,by decide,?_,?_⟩
  · ext S; constructor
    · rintro ⟨w,rfl⟩; exact ⟨_,(folds w 0).symm⟩
    · rintro ⟨q,rfl⟩; exact ⟨entry q,by dsimp only; rw [folds,reached]⟩
  · intro q r; constructor
    · intro h; exact Set.ext_iff.mp h []
    · intro h; ext w
      change 13 ∈ row (machine.evalFrom q w) ↔ 13 ∈ row (machine.evalFrom r w)
      rw [←decide_eq_true_eq (p := 13 ∈ row (machine.evalFrom q w)),
        ←decide_eq_true_eq (p := 13 ∈ row (machine.evalFrom r w))]
      change tag (machine.evalFrom q w) = true ↔ tag (machine.evalFrom r w) = true
      have e : tag q = tag r := by simp only [tag,h]
      rw [parity,parity,e]
  · intro w
    change 13 ∈ row (machine.evalFrom 0 w) ↔ _
    rw [← decide_eq_true_eq (p := 13 ∈ row (machine.evalFrom 0 w))]
    change tag (machine.evalFrom 0 w) = true ↔ _
    rw [parity]; have e : tag 0 = true := by decide
    rw [e]; split_ifs <;> simp_all

end FiveParity
