/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Parsing the ordered leaf-depth list of a full binary shape -/

@[expose] public section
namespace LeafDepthParser

/-- **A binary production shape forgets all internal nonterminals and leaf terminals.**
Leaves stand for terminal-producing variables and branches for binary productions. Empty
productions at the start are not represented by this nonempty tree model.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.8.1, binary parse-tree argument, pp. 125–127,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This uses the binary
shapes occurring in the Chomsky-normal-form tree bound. -/
inductive Shape where
  | leaf | fork (left right : Shape)
  deriving DecidableEq, Repr

/-- **Write down the absolute depth of each leaf in its left-to-right order.**
Start the root at a chosen depth. Each child increases that depth by one. The list is
nonempty even for the tree consisting of one terminal-producing variable.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.8.1, binary parse-tree argument, pp. 125–127,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text counts
leaves using levels; this records their ordered levels instead. -/
def levels : Shape → Nat → List Nat
  | .leaf,d => [d] | .fork l r,d => levels l (d+1) ++ levels r (d+1)

/-- **Consume one tree at a given depth and leave the following depths untouched.**
The fuel bounds recursive nesting. A depth equal to the expected one makes a leaf;
a larger next depth starts two children, and a shallower depth cannot start this tree.
Failure and a successful parse with leftover entries are distinct outcomes.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.8.1, binary parse-tree argument, pp. 125–127,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This parser
reconstructs only the ordered binary shape, not production labels. -/
def readOne : Nat → Nat → List Nat → Option (Shape × List Nat)
  | 0,_,_ => none | _+1,_,[] => none
  | n+1,d,k::ks => if k=d then some (.leaf,ks) else if d<k then do
      let (l,rest) ← readOne n (d+1) (k::ks)
      let (r,out) ← readOne n (d+1) rest
      return (.fork l r,out)
    else none

/-- **The leaf-depth sequence uniquely determines the ordered full binary shape.**
Every success consumes precisely the depth sequence of its result. Conversely a tree at
the front of a stream is recovered with the exact remaining suffix when its leaf count
is available as fuel. In particular two trees with the same ordered profile are equal.
This is a statement about shape: different grammar rules can label the same shape.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§3.8.1, binary parse-tree argument, pp. 125–127,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source uses
binary branching to bound yield size. Reconstruction and the prefix parsing property are
obtained here for the resulting unlabeled shapes. -/
theorem reconstruct (t : Shape) (d : Nat) :
    (∀ n xs u rest, readOne n d xs=some (u,rest) → xs=levels u d++rest) ∧
    (∀ n ≥ (levels t d).length, ∀ extra, readOne n d (levels t d++extra)=some (t,extra)) ∧
    ∀ u, levels t d=levels u d → t=u := by
  have pos (s : Shape) (b) : (levels s b).length>0 ∧ ∀ x ∈ levels s b, b≤x := by
    induction s generalizing b with
    | leaf => simp [levels]
    | fork l r ih jh => simp [levels]; have := ih (b+1); have := jh (b+1); grind
  have sound (n b xs u rest) (h : readOne n b xs=some (u,rest)) : xs=levels u b++rest := by
    induction n generalizing b xs u rest with
    | zero => simp [readOne] at h
    | succ n ih => cases xs with
      | nil => simp [readOne] at h
      | cons k ks =>
        by_cases eq : k=b
        · obtain ⟨rfl,rfl⟩ : Shape.leaf=u ∧ ks=rest := by simpa [readOne,eq] using h
          simp [levels,eq]
        · by_cases lt : b<k
          · cases l : readOne n (b+1) (k::ks) with
            | none => simp [readOne,eq,lt,l] at h
            | some lr =>
              obtain ⟨left,z⟩ := lr
              cases r : readOne n (b+1) z with
              | none => simp [readOne,eq,lt,l,r] at h
              | some rr =>
                obtain ⟨right,tail⟩ := rr
                obtain ⟨rfl,rfl⟩ : Shape.fork left right=u ∧ tail=rest := by
                  simpa [readOne,eq,lt,l,r] using h
                rw [ih _ _ _ _ l,ih _ _ _ _ r,levels,List.append_assoc]
          · simp [readOne,eq,lt] at h
  have full (s : Shape) (b n) (hn : (levels s b).length≤n) (z) :
      readOne n b (levels s b++z)=some (s,z) := by
    induction s generalizing b n z with
    | leaf => cases n <;> simp_all [levels,readOne]
    | fork l r il ir =>
      have lp := (pos l (b+1)).1; have rp := (pos r (b+1)).1
      cases n with
      | zero => simp only [levels,List.length_append] at hn; omega
      | succ n =>
        have lh : (levels l (b+1)).length≤n := by simp [levels] at hn; omega
        have rh : (levels r (b+1)).length≤n := by simp [levels] at hn; omega
        have hl := il (b+1) n lh (levels r (b+1)++z); have hr := ir (b+1) n rh z
        cases e : levels l (b+1) with
        | nil => simp [e] at lp
        | cons k ks =>
          have high := (pos l (b+1)).2 k (by simp [e]); simp only [e,List.cons_append] at hl
          simp [levels,e,List.append_assoc,readOne,show k≠b by omega,show b<k by omega,hl,hr]
  refine ⟨fun n xs u r => sound n d xs u r,fun n h z => full t d n h z,?_⟩
  intro u eq; have a := full t d _ (le_refl _) []; have b := full u d _ (le_refl _) []
  rw [eq] at a; simp_all

end LeafDepthParser
