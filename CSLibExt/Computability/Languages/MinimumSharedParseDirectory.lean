/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! # Minimum shared storage for a specified ordered tree -/

@[expose] public section
namespace ParseDirectory

/-- **A tree has labelled leaves and unlabelled ordered binary internal nodes.**
Internal nodes carry no nonterminal label, so two subtrees with the same children are equal even
when a grammar would derive them from different nonterminals. Tree equality retains the entire
bracketing and all leaf labels, not just the terminal word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary production shapes. Defined here. -/
inductive Tree (A : Type*) where
  | leaf (a : A) | fork (l r : Tree A)
  deriving DecidableEq, Repr

/-- **The subtree inventory contains each distinct rooted subtree, including the whole tree.**
Repeated occurrences of the same labelled tree contribute only one entry.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary production shapes. Defined here. -/
def nodes {A : Type*} [DecidableEq A] : Tree A → Finset (Tree A)
  | .leaf a => {.leaf a} | .fork l r => insert (.fork l r) (nodes l ∪ nodes r)

/-- **Each entry of an acyclic directory is a leaf or joins two earlier entries.**
Entries are displayed by their expanded values with the newest first. Tail membership
means that the child value is available at an earlier index. Indices may be reused and
distinct entries may initially have the same value.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary production shapes. Defined here. -/
def Legal {A : Type*} : List (Tree A) → Prop
  | [] => True
  | .leaf _::s => Legal s
  | .fork l r::s => l ∈ s ∧ r ∈ s ∧ Legal s

/-- **Interning a tree extends the current directory while retaining its previous entries.**
Previously stored values can be used again. A fresh binary value is recorded after its
children have become available.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary production shapes. Defined here. -/
def store {A : Type*} [DecidableEq A] : Tree A → List (Tree A) → List (Tree A)
  | .leaf a,s => if .leaf a ∈ s then s else .leaf a::s
  | .fork l r,s => let t := store r (store l s)
                   if .fork l r ∈ t then t else .fork l r::t

/-- **One entry per distinct subtree is necessary and sufficient.**
Starting empty, interning produces a valid directory with no repeated entries containing
exactly the subtree inventory. Any valid directory containing the specified tree must
store at least that many entries, even when it also stores irrelevant trees or duplicates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
binary production shapes. Proved here. -/
theorem minimum {A : Type*} [DecidableEq A] (t : Tree A) :
    let xs := store t []
    Legal xs ∧ xs.Nodup ∧ xs.toFinset=nodes t ∧ xs.length=(nodes t).card ∧
    ∀ ys, Legal ys → t ∈ ys → xs.length≤ys.length := by
  have self (v : Tree A) : v ∈ nodes v := by cases v <;> simp [nodes]
  have law (v : Tree A) (s : List (Tree A)) (ok : Legal s) (d : s.Nodup) :
      Legal (store v s) ∧ (store v s).Nodup ∧ (store v s).toFinset=s.toFinset ∪ nodes v := by
    induction v generalizing s with
    | leaf a => by_cases h : Tree.leaf a ∈ s <;> simp_all [store,nodes,Legal]
    | fork l r il ir =>
      obtain ⟨v1,v2,v3⟩ := il s ok d; obtain ⟨u1,u2,u3⟩ := ir (store l s) v1 v2
      let z := store r (store l s)
      have setZ : z.toFinset=s.toFinset ∪ nodes l ∪ nodes r := u3.trans (by rw [v3])
      have mem (i : Tree A) : i ∈ z ↔ i ∈ s ∨ i ∈ nodes l ∨ i ∈ nodes r := by
        rw [←List.mem_toFinset,setZ]; simp
      change Legal (if _ then z else _) ∧ _
      by_cases h : Tree.fork l r ∈ z <;> simp only [store,show store r (store l s)=z from rfl,
        *] <;> simp_all [Legal,nodes,Finset.ext_iff] <;> grind
  have closed (s : List (Tree A)) (ok : Legal s) (v : Tree A) (m : v ∈ s) :
      nodes v ⊆ s.toFinset := by
    induction s generalizing v with
    | nil => simp at m
    | cons x s ih =>
      have embed (u) (sub : nodes u ⊆ s.toFinset) : nodes u ⊆ (x::s).toFinset := by
        intro b hb; simp [sub hb]
      cases x with
      | leaf a => rcases List.mem_cons.mp m with rfl|m
                  · simp [nodes]
                  · exact embed _ (ih ok _ m)
      | fork l r => obtain ⟨hl,hr,ok⟩ := ok; rcases List.mem_cons.mp m with rfl|m
                    · have il := ih ok l hl; have ir := ih ok r hr
                      simp [nodes]; grind
                    · exact embed _ (ih ok _ m)
  obtain ⟨valid,nd,eq⟩ := law t [] trivial (by simp)
  dsimp only; have allS : (store t []).toFinset=nodes t := by simpa using eq
  have len : (store t []).length=(nodes t).card := by
    rw [←allS,List.toFinset_card_of_nodup nd]
  refine ⟨valid,nd,allS,len,?_⟩; intro ys ok m; rw [len]
  exact (Finset.card_le_card (closed ys ok t m)).trans ys.toFinset_card_le

/-- **An index entry stores a terminal or two references to older entries.**
Index zero denotes the next older value. The two references in a fork may coincide.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
binary parse shapes. Defined here. -/
inductive Entry (A : Type*) where
  | terminal (a : A) | join (leftIndex rightIndex : Nat)
  deriving Repr

/-- **Decode an index directory, rejecting an out-of-range reference.**
The expanded values and the entries have the same newest-first order. A rejected tail
makes the entire directory invalid.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
the production shapes. Defined here. -/
def expand {A : Type*} : List (Entry A) → Option (List (Tree A))
  | [] => some []
  | e::es => do
    let s ← expand es
    match e with
    | .terminal a => return Tree.leaf a::s
    | .join i j => let l ← s[i]?; let r ← s[j]?; return Tree.fork l r::s

/-- **Legal expanded directories are exactly the successful index decodings of the same length.**
There is one physical entry per expanded directory position, including when two values
use the same child. A numeric reference that is too large cannot produce an extra tree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, binary production shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text specifies
the underlying binary productions. Proved here. -/
theorem encodable {A : Type*} (s : List (Tree A)) :
    (Legal s ↔ ∃ es, expand es=some s) ∧ ∀ es, expand es=some s → es.length=s.length := by
  have decodeOK (es : List (Entry A)) (xs : List (Tree A)) (ok : expand es=some xs) :
      Legal xs ∧ es.length=xs.length := by
    induction es generalizing xs with
    | nil => have eq : []=xs := Option.some.inj ok; subst xs; exact ⟨trivial,rfl⟩
    | cons e es ih =>
      cases tail : expand es with
      | none => simp [expand,tail] at ok
      | some ts => obtain ⟨leg,len⟩ := ih _ tail; cases e with
        | terminal a => have eq : Tree.leaf a::ts=xs := by simpa [expand,tail] using ok
                        subst xs; exact ⟨leg,by simp [len]⟩
        | join i j => cases l : ts[i]? with
          | none => simp [expand,tail,l] at ok
          | some left => cases r : ts[j]? with
            | none => simp [expand,tail,l,r] at ok
            | some right =>
              have eq : Tree.fork left right::ts=xs := by simpa [expand,tail,l,r] using ok
              subst xs; exact ⟨⟨List.mem_of_getElem? l,List.mem_of_getElem? r,leg⟩,by simp [len]⟩
  refine ⟨⟨?_,fun ⟨es,h⟩ => (decodeOK es _ h).1⟩,fun es h => (decodeOK es _ h).2⟩
  intro leg; induction s with
  | nil => exact ⟨[],rfl⟩
  | cons t s ih => cases t with
    | leaf a => obtain ⟨es,e⟩ := ih leg; exact ⟨.terminal a::es,by simp [expand,e]⟩
    | fork l r => obtain ⟨hl,hr,leg⟩ := leg; obtain ⟨es,e⟩ := ih leg
                  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
                  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
                  exact ⟨.join i j::es,by simp [expand,e,hi,hj]⟩

end ParseDirectory
