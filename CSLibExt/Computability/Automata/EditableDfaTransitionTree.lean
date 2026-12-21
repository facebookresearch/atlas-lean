/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Single-letter edits in a tree of DFA transition summaries -/

@[expose] public section
namespace SegmentRun

/-- **An ordered nonempty word tree has a cached action and length at every internal node.**
The leaves carry single alphabet letters. There is no balancing assumption, and an
invalid internal cache need not describe its descendants.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
inductive Tree (A Q : Type*) where
  | leaf (a : A) | fork (n : Nat) (f : Q → Q) (l r : Tree A Q)

/-- **The underlying word, independently of the caches, is the leaf sequence.**
Concatenation respects the left-to-right order of the children.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def word {A Q : Type*} : Tree A Q → List A
  | .leaf a => [a] | .fork _ _ l r => word l++word r

/-- **The exposed summary of a node consists of its word length and its state action.**
At a leaf these are one and the transition on that letter. At a fork both are cached.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def summary {A Q : Type*} (M : DFA A Q) : Tree A Q → Nat × (Q → Q)
  | .leaf a => (1,fun q => M.step q a) | .fork n f _ _ => (n,f)

/-- **A valid tree has correct length and action summaries throughout.**
Correctness of an action is required at every start state, not just the initial state.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def Valid {A Q : Type*} (M : DFA A Q) : Tree A Q → Prop
  | .leaf _ => True | .fork n f l r => Valid M l ∧ Valid M r ∧ n=(word l++word r).length ∧
      ∀ q, f q=M.evalFrom q (word l++word r)

/-- **Joining two trees stores the sum of their lengths and the composed word action.**
The right-hand action receives the state returned by the left-hand action.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def join {A Q : Type*} (M : DFA A Q) (l r : Tree A Q) : Tree A Q :=
  .fork ((summary M l).1+(summary M r).1) ((summary M r).2 ∘ (summary M l).2) l r

/-- **The indexed edit replaces one leaf and counts each rebuilt node once.**
None indicates an invalid position in a valid tree. A successful result retains the
untouched sibling at each ancestor. The cost is rebuilt nodes, not DFA transition time.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def edit {A Q : Type*} (M : DFA A Q) : Tree A Q → Nat → A → Option (Tree A Q × Nat)
  | .leaf _,i,a => if i=0 then some (.leaf a,1) else none
  | .fork _ _ l r,i,a => if i<(summary M l).1 then
      (edit M l i a).map (fun (t,k) => (join M t r,k+1)) else
      (edit M r (i-(summary M l).1) a).map (fun (t,k) => (join M l t,k+1))

/-- **Height and path length for a specified index.**
Returns a pair: the first component is the height of the tree in nodes (a leaf has height one);
the second is the number of nodes on the root-to-leaf path that the index selects, going left
exactly when the index is less than the left child's word length and otherwise subtracting that
length. This measurement ignores the caches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Defined here. -/
def route {A Q : Type*} : Tree A Q → Nat → Nat × Nat
  | .leaf _,_ => (1,1)
  | .fork _ _ l r,i => let a := route l i; let b := route r (i-(word l).length)
                       (1+max a.1 b.1,1+(if i<(word l).length then a.2 else b.2))

/-- **An edit at a legal index preserves the cache and rebuilds exactly one root-to-leaf path.**
The replacement may equal the old symbol. On success, only that word position changes,
and the number of rebuilt nodes is the path length, at most the height measured in nodes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
transition function on words, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes deterministic word transitions. Proved here. -/
theorem update {A Q : Type*} (M : DFA A Q) (t : Tree A Q) (h : Valid M t)
    (i : Nat) (a : A) :
    ((edit M t i a).isSome ↔ i<(word t).length) ∧ ∀ u k, edit M t i a=some (u,k) →
      Valid M u ∧ word u=(word t).set i a ∧ k=(route t i).2 ∧ k≤(route t i).1 := by
  have sound (u : Tree A Q) (ok : Valid M u) : (summary M u).1=(word u).length ∧
      ∀ q, (summary M u).2 q=M.evalFrom q (word u) := by cases u <;> simp_all [summary,word,Valid]
  have joined (l r : Tree A Q) (hl : Valid M l) (hr : Valid M r) : Valid M (join M l r) := by
    obtain ⟨ll,el⟩ := sound l hl; obtain ⟨rr,er⟩ := sound r hr
    simp [join,Valid,hl,hr,ll,rr,el,er,DFA.evalFrom_of_append]
  induction t generalizing i with
  | leaf x => cases i <;> simp [word,edit,Valid,route]
  | fork n f l r il ir =>
    obtain ⟨hl,hr,_⟩ := h; have sz := (sound l hl).1
    by_cases left : i<(word l).length
    · obtain ⟨yes,spec⟩ := il hl i
      rw [edit,ite_eq_left (by simpa [sz] using left)]
      constructor
      · simp [yes,word]; omega
      · intro u k eq; obtain ⟨⟨v,c⟩,ev,eq⟩ := Option.map_eq_some_iff.mp eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; obtain ⟨ok,z,cost,lim⟩ := spec v c ev
        refine ⟨joined _ _ ok hr,?_,?_,?_⟩
        · simp [word,join,z,left]
        · simp [route,left,cost,Nat.add_comm]
        · simp [route]; omega
    · obtain ⟨yes,spec⟩ := ir hr (i-(word l).length)
      rw [edit,ite_eq_right (by simpa [sz] using left),sz]
      constructor
      · simp [yes,word]; omega
      · intro u k eq; obtain ⟨⟨v,c⟩,ev,eq⟩ := Option.map_eq_some_iff.mp eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; obtain ⟨ok,z,cost,lim⟩ := spec v c ev
        refine ⟨joined _ _ hl ok,?_,?_,?_⟩
        · simp [word,join,z,List.set_append,left]
        · simp [route,left,cost,Nat.add_comm]
        · simp [route]; omega

end SegmentRun
