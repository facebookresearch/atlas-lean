/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Residual widths for a fixed-order Boolean computation -/

@[expose] public section
namespace CutMemory
open Finset

/-- **The word layer consists of all bit strings with the specified length.**
Length zero has the empty string as its only member.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Defined here. -/
def words : Nat → Finset (List Bool)
  | 0 => {[]} | n+1 => (words n).image (·++[false]) ∪ (words n).image (·++[true])

/-- **The residual after a prefix is its finite set of accepting completions at the given length.**
Completions of any other length are outside this residual. Prefixes need not have distinct
residuals, even when every input bit must be read in the same order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Defined here. -/
def residual (f : List Bool → Bool) (r : Nat) (p : List Bool) :=
  (words r).filter (fun s => f (p++s))

/-- **The canonical memory layer has one state per distinct residual of a reachable prefix.**
Here $k$ is the number of bits already read and $r$ is the number remaining. At length
zero the layer also includes the residual of the empty prefix.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Defined here. -/
def layer (f : List Bool → Bool) (k r : Nat) := (words k).image (residual f r)

/-- **A next-bit restriction is the residual state after reading that bit.**
Its elements are the length-$r$ suffixes accepted from the old state after the specified
new bit. It is a total operation on finite sets, including noncanonical ones.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Defined here. -/
def restrict (r : Nat) (b : Bool) (S : Finset (List Bool)) := (words r).filter (fun s => b::s ∈ S)

/-- **The least reachable width is the residual count at each input cut.**
After $k$ successive bits of a fixed-order computation, any correct summary must support
all accept/reject answers on the remaining fixed-length suffixes. The number of distinct
summary values in use is at least the residual count. Storing the residual attains it;
both possible next-bit operations together give all reachable states of the next cut.
No minimization over permutations of input variables is asserted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Proved here. -/
theorem width (f : List Bool → Bool) (k r : Nat) :
    (∀ p : List Bool, p.length=k → ∀ s : List Bool,s.length=r →
      (s ∈ residual f r p ↔ f (p++s)=true)) ∧
    layer f (k+1) r=(layer f k (r+1)).image (restrict r false) ∪
      (layer f k (r+1)).image (restrict r true) ∧
    ∀ {Q : Type} [DecidableEq Q] (save : List Bool → Q) (readout : Q → List Bool → Bool),
      (∀ p ∈ words k, ∀ s ∈ words r, readout (save p) s=f (p++s)) →
      (layer f k r).card≤((words k).image save).card := by
  have mem (n : Nat) (s : List Bool) : s ∈ words n ↔ s.length=n := by
    induction n generalizing s with
    | zero => simp [words]
    | succ n ih => induction s using List.reverseRecOn with
      | nil => simp [words]
      | append_singleton t b _ => cases b <;> simp [words,ih]
  have step (p : List Bool) (b : Bool) :
      residual f r (p++[b])=restrict r b (residual f (r+1) p) := by
    ext s; simp [residual,restrict,mem,List.append_assoc]
  refine ⟨by intro p _ s len; simp [residual,mem,len],?_,?_⟩
  · simp [layer,words,Finset.image_union,Finset.image_image,Function.comp_def,step]
  · intro Q _ save readout ok
    let D (q : Q) := (words r).filter (fun s => readout q s)
    have repr (p) (h : p ∈ words k) : residual f r p=D (save p) := by
      ext s; simp only [residual,D,mem_filter]; by_cases hs : s ∈ words r <;> simp_all
    have same : layer f k r=(((words k).image save).image D) := by
      simp only [layer,image_image]; apply image_congr; exact repr
    rw [same]; exact card_image_le

/-- **The minimum cut width is attained by storing the residual itself.**
For a specified prefix length and suffix length, compare all deterministic summaries
that answer the function correctly for every suffix in that layer. Only states actually
attained by prefixes of the given length enter the count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision-tree input and query model, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source defines Boolean decision
trees. Proved here. -/
theorem attained (f : List Bool → Bool) (k r : Nat) :
    IsLeast {n : Nat | ∃ (Q : Type) (d : DecidableEq Q) (save : List Bool → Q)
      (out : Q → List Bool → Bool), (∀ p ∈ words k, ∀ s ∈ words r, out (save p) s=f (p++s)) ∧
        (let _ := d; ((words k).image save).card)=n} (layer f k r).card := by
  classical
  constructor
  · refine ⟨Finset (List Bool),inferInstance,residual f r,fun q s => decide (s ∈ q),?_,rfl⟩
    intro p _ s hs; simp [residual,hs]
  · rintro n ⟨Q,d,save,out,ok,rfl⟩; let _ := d
    exact (width f k r).2.2 save out ok

end CutMemory
