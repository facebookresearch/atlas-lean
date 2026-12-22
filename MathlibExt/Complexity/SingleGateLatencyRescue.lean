/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Latency improvement from shortening one specified gate occurrence -/

@[expose] public section
namespace LatencyRescue

/-- **A binary formula has zero-delay inputs and internal gates carrying nonnegative delays.**
Both inputs to each gate are evaluated in parallel and the gate waits for the slower one.
There is no sharing or resource contention in the model.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit gates, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book describes gate circuits.
Defined here. -/
inductive Tree where
  | input | gate (delay : Nat) (l r : Tree)
  deriving DecidableEq

/-- **Latency is the latest input-to-output arrival time.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit gates, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the gate structure.
Defined here. -/
def time : Tree → Nat
  | .input => 0 | .gate d l r => d+max (time l) (time r)

/-- **A repair reduces one addressed gate delay, saturating at zero.**
False descends left and true descends right. Invalid addresses and input occurrences
are unchanged; the empty address denotes the root.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit gates, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives the formula gate
setting. Defined here. -/
def fix (k : Nat) : Tree → List Bool → Tree
  | .input,_ => .input | .gate d l r,[] => .gate (d-k) l r
  | .gate d l r,false::s => .gate d (fix k l s) r
  | .gate d l r,true::s => .gate d l (fix k r s)

/-- **An address report gives the gate delay and the longest through and bypass path lengths.**
The accumulated prefix covers the strict ancestors. The bypass accumulator includes all
sibling subtrees left along the descent, with zero when none exist. Input and invalid
addresses return none.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit gates, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies gates with two
inputs. Defined here. -/
def report : Tree → List Bool → Nat → Nat → Option (Nat × Nat × Nat)
  | .input,_,_,_ => none
  | .gate d l r,[],p,b => some (d,p+time (.gate d l r),b)
  | .gate d l r,false::s,p,b => report l s (p+d) (max b (p+d+time r))
  | .gate d l r,true::s,p,b => report r s (p+d) (max b (p+d+time l))

/-- **A deadline is reachable at one site exactly when both bypass and maximum saving allow it.**
For a valid report, shortening by $k$ changes the through time by the smaller of $k$
and the original local delay; it leaves bypass paths untouched. If feasible, the least
requested reduction equals the original through time above the deadline, truncated at
zero. Gates tied with a bypass critical path cannot reduce that path's latency.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Definition 6.1, circuit gates, pp. 102–103,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the formula
structure. Proved here. -/
theorem rescue (t : Tree) (s : List Bool) :
    match report t s 0 0 with
    | none => ∀ k,time (fix k t s)=time t
    | some (d,h,b) => (∀ k,time (fix k t s)=max b (h-min k d)) ∧
        ∀ T,((∃ k,time (fix k t s)≤T) ↔ b≤T ∧ h≤T+d) ∧
          (b≤T → h≤T+d → IsLeast {k | time (fix k t s)≤T} (h-T)) := by
  have run (u : Tree) (a : List Bool) (p base k : Nat) :
      match report u a p base with
      | none => fix k u a=u
      | some (d,h,b) => max base (p+time (fix k u a))=max b (h-min k d) := by
    induction a generalizing u p base with
    | nil => cases u with
      | input => rfl
      | gate d l r => simp only [report,fix,time]; omega
    | cons b a ih => cases u with
      | input => rfl
      | gate d l r =>
        cases b
        · have v := ih l (p+d) (max base (p+d+time r))
          cases e : report l a (p+d) (max base (p+d+time r)) with
          | none => simp only [report,e,fix] at *; rw [v]
          | some z => obtain ⟨d',h,b⟩ := z; simp only [report,e,fix,time] at *; omega
        · have v := ih r (p+d) (max base (p+d+time l))
          cases e : report r a (p+d) (max base (p+d+time l)) with
          | none => simp only [report,e,fix] at *; rw [v]
          | some z => obtain ⟨d',h,b⟩ := z; simp only [report,e,fix,time] at *; omega
  cases eq : report t s 0 0 with
  | none => intro k; have h := run t s 0 0 k; simp only [eq] at h; rw [h]
  | some z =>
    obtain ⟨d,h,b⟩ := z
    have law (k) : time (fix k t s)=max b (h-min k d) := by simpa [eq] using run t s 0 0 k
    refine ⟨law,?_⟩; intro T
    have least (cap : b≤T) (room : h≤T+d) : IsLeast {k | time (fix k t s)≤T} (h-T) := by
      constructor
      · change time (fix _ t s)≤T; rw [law]; omega
      · intro k m; change time (fix k t s)≤T at m; rw [law] at m; omega
    refine ⟨⟨?_,fun ⟨cap,room⟩ => ⟨_,(least cap room).1⟩⟩,least⟩
    rintro ⟨k,good⟩; rw [law] at good; omega

end LatencyRescue
