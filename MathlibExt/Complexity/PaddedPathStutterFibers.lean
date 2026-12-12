/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Padded paths with all stationary ticks erased -/

@[expose] public section
namespace StutterFibers

/-- **Erase stationary ticks from a vertex trace with a given initial vertex.**
The list records the vertex after each tick. A later visit to an old vertex is kept if it
follows a different vertex. Self loops and waits cannot be distinguished in this model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3.1, proof of Theorem 4.12, p. 82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This forgets holding steps in the
bounded configuration-path representation. -/
def erase {V : Type*} [DecidableEq V] : V → List V → List V
  | _,[] => [] | p,q::s => if p=q then erase q s else q::erase q s

/-- **Enumerate padded vertex lists with a given schedule length and sequence of advances.**
At a tick one may stay, or use the next nonstationary advance. The latter choice is only
available if an advance remains. Correctness below assumes consecutive vertices of the
prescribed path differ, so the two branches cannot produce the same list.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3.1, proof of Theorem 4.12, p. 82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This counts bounded-length witnesses
rather than deciding reachability. -/
def pads {V : Type*} [DecidableEq V] : Nat → V → List V → Finset (List V)
  | 0,_,u => if u=[] then {[]} else ∅
  | n+1,p,[] => (pads n p []).image (p::·)
  | n+1,p,q::s => (pads n p (q::s)).image (p::·) ∪ (pads n q s).image (q::·)

/-- **A prescribed path of $m$ nonstationary steps has precisely $\binom Nm$ padded traces.**
Take an initial vertex and a list of successive different neighbors. The image consists
of exactly the lists of length $N$ that erase to those successive vertices. The result
allows repeated vertices at nonadjacent times. Taking $N=2^h$ counts the schedules in a
binary midpoint horizon without counting choices of labels for genuine self loops.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.3.1, proof of Theorem 4.12, p. 82,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text splits bounded paths by
midpoint. The count of the entire fiber over one nonstationary path is an additional
combinatorial calculation. -/
theorem count {V : Type*} [DecidableEq V] (n : Nat) (p : V) (u : List V)
    (nonstay : (p::u).IsChain (· ≠ ·)) :
    (∀ w, w ∈ pads n p u ↔ w.length=n ∧ erase p w=u) ∧
    (pads n p u).card=n.choose u.length := by
  induction n generalizing p u with
  | zero => cases u <;> simp [pads,Nat.choose_zero_succ] <;> grind [erase]
  | succ n ih =>
    cases u with
    | nil =>
      obtain ⟨mem,sz⟩ := ih p [] (by simp)
      constructor
      · intro w; cases w with
        | nil => simp [pads]
        | cons a w => by_cases e : a=p <;> simp [pads,mem,erase,e,Ne.symm]
      · rw [pads,Finset.card_image_of_injective _ List.cons_injective,sz]; simp
    | cons q s =>
      have ne : p≠q := (List.isChain_cons_cons.mp nonstay).1
      obtain ⟨keep,k⟩ := ih p (q::s) nonstay
      obtain ⟨jump,j⟩ := ih q s (List.isChain_cons_cons.mp nonstay).2
      constructor
      · intro w; cases w with
        | nil => simp [pads]
        | cons a w => by_cases e : p=a <;> simp [pads,keep,jump,erase,e] <;> grind
      · rw [pads,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ List.cons_injective,
          Finset.card_image_of_injective _ List.cons_injective,k,j,List.length_cons,
          Nat.choose_succ_succ]
        · exact Nat.add_comm ..
        · rw [Finset.disjoint_left]; simp; grind

end StutterFibers
