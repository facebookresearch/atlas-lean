/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Independent sets on a cycle with diametrical chords -/

@[expose] public section
namespace ChordPacking

/-- **Check the horizontal and twisted seam edges after choosing at most one vertex per rung.**
Identify column $i$ with the two opposite vertices $i$ and $i+m$ on the long cycle of
length $2m$. Some false denotes top and some true denotes bottom. Adjacent columns in the
interior may not select the same rail. At the seam, the top rail leads into the bottom
rail, so two occupied end columns must instead select the same rail. None leaves a gap.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the
independent-set test in the two-rail presentation of the example. -/
def check (first prev : Option Bool) : List (Option Bool) → Bool
  | [] => decide (first=none ∨ prev=none ∨ first=prev)
  | x::s => decide (prev=none ∨ x=none ∨ x≠prev) && check first x s

/-- **The checker enforces exactly the rail edges and the two twisted boundary edges.**
At neighboring columns equal occupied rails would include an interior edge, whereas at
the seam it is opposite occupied rails that would include an edge. Chord edges are
excluded by the option representation itself: a column selects at most one of its vertices.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This translates the
adjacencies of the displayed cycle and chords into the local tests used by the packing bound. -/
theorem edges (first prev : Option Bool) (s : List (Option Bool)) : check first prev s=true ↔
    (prev::s).IsChain (fun a b => a=none ∨ b=none ∨ b≠a) ∧
    (first=none ∨ s.getLastD prev=none ∨ first=s.getLastD prev) := by
  induction s generalizing prev with
  | nil => simp [check]
  | cons a s ih =>
    have last : (a::s).getLastD prev=s.getLastD a := by cases s <;> rfl
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,ih,List.isChain_cons_cons,last,and_assoc]

/-- **Generate successive occupied rungs with alternating rail choices.**
The parameter supplies the first rail. A missing rung can be inserted separately to
remove a seam constraint when the full alternating pattern does not close.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This builds candidate
packings in the textbook cubic graph. -/
def zig : Nat → Bool → List (Option Bool)
  | 0,_ => [] | n+1,b => some b :: zig n (!b)

/-- **One can occupy every rung exactly in the odd case, and otherwise all but one.**
With $k+1$ rungs in the two-rail model, every legal packing meets the stated bound and
some legal packing attains it. The simple cubic graph in the text has at least two rungs.
The same equations also describe the one-rung boundary of the rail test.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.2, Theorem 1.3.5, p. 10,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book proves
regularity of degree three, not this independence number. The parity obstruction and explicit
near-full packing are derived here. -/
theorem sharp (k : Nat) :
    let cap := if k%2=0 then k+1 else k
    (∀ f s, s.length=k → check f f s=true → ((f::s).countP Option.isSome)≤cap) ∧
    ∃ f s, s.length=k ∧ check f f s=true ∧ (f::s).countP Option.isSome=cap := by
  have len (n b) : (zig n b).length=n ∧ (zig n b).countP Option.isSome=n := by
    induction n generalizing b with
    | zero => simp [zig]
    | succ n ih => simp [zig,ih]
  have path (f : Option Bool) (p : Bool) (n : Nat) :
      check f (some p) (zig n (!p))=decide (f=none ∨ f=some (if n%2=0 then p else !p)) := by
    induction n generalizing p with
    | zero => simp [check,zig]
    | succ n ih =>
      have prev :=  ih (!p)
      have parity : ((n+1)%2=0) ↔ n%2≠0 := by omega
      cases p <;> by_cases e : n%2=0 <;> simpa [check,zig,e,parity] using prev
  have forced (f : Option Bool) (p : Bool) (s : List (Option Bool))
      (h : check f (some p) s=true) (all : s.countP Option.isSome=s.length) :
      s=zig s.length (!p) := by
    induction s generalizing p with
    | nil => rfl
    | cons a s ih =>
      have le := List.countP_le_length (p:=Option.isSome) (l:=s)
      cases a with
      | none => simp at all; omega
      | some b =>
        have bd : b≠p ∧ check f (some b) s=true := by simpa [check] using h
        have tail : s.countP Option.isSome=s.length := by simpa using all
        have eq : b=!p := (show ∀ x y : Bool, x≠y → x=!y by decide) b p bd.1
        simp only [List.length_cons,zig]; congr 1
        · exact congrArg some eq
        · simpa only [eq] using ih b bd.2 tail
  dsimp only; constructor
  · intro f s l h; have le := List.countP_le_length (p:=Option.isSome) (l:=s)
    cases f with
    | none => simp; split <;> omega
    | some b => simp only [List.countP_cons_of_pos (by simp : (some b).isSome=true)]; split
                · omega
                · rename_i odd; by_contra! bad
                  have all : s.countP Option.isSome=s.length := by omega
                  have eq := forced _ b s h all; rw [eq,path] at h
                  have notEven : s.length%2≠0 := by omega
                  cases b <;> simp [notEven] at h
  · by_cases even : k%2=0
    · exact ⟨some false,zig k true,(len ..).1,by simpa [path,even] using path (some false) false k,
        by simp [len,even]⟩
    · refine ⟨none,zig k true,(len ..).1,?_,by simp [len,even]⟩
      cases k with
      | zero => rfl
      | succ k => simpa [zig,check] using path none true k

end ChordPacking
