/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Infix
import Mathlib.Tactic

/-! # A stopped prefix potential for fair-bit pattern searches -/

@[expose] public section
namespace PatternStake

/-- **A word of length $j$ pays $2^j$ if it prefixes the newest-first history.**
Store the history newest first and the target in reverse reading order. A word of length
$j$ pays $2^j$ if it is a prefix of the history and zero otherwise; the empty word pays
$1$. A prefix match in these lists means a suffix match in ordinary reading order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7, Exercise 8, p. 133, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This specializes a directed reachability experiment to the binary word-search walk. -/
def reward (p h : List Bool) := if p <+: h then 2^p.length else 0

/-- **Sum the scores of the nonempty tails of the stored target.**
The bank sums, over the nonempty tails of the stored target, the score of the tail: a tail
of length $j$ pays $2^j$ if it prefixes the newest-first history and zero otherwise.
Dropping the first letter of the stored target removes only the full-target contribution.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7, Exercise 8, p. 133, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This finite potential counts progress toward hitting the designated pattern. -/
def bank : List Bool → List Bool → Nat
  | [],_ => 0 | b::s,h => bank s h+reward (b::s) h

/-- **At the target, the bank is the sum of $2^j$ over its nonempty borders.**
Evaluated against the stored target itself, the bank counts the nonempty tails of the
stored target that are also prefixes of it. Each such border of length $j$, including the
full word when it is nonempty, contributes $2^j$.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7, Exercise 8, p. 133, <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the explicit overlap correction for the pattern walk studied here. -/
theorem borders (p : List Bool) : bank p p =
    ((p.tails.filter (fun s => !s.isEmpty && decide (s <+: p))).map (fun s => 2^s.length)).sum := by
  have law (s h : List Bool) : bank s h=
      ((s.tails.filter (fun v => !v.isEmpty && decide (v <+: h))).map
        (fun v => 2^v.length)).sum := by
    induction s with
    | nil => simp [bank]
    | cons a s ih =>
      by_cases pre : a::s <+: h <;> simp [bank,reward,List.tails,pre,ih,Nat.add_comm]
  exact law p p

/-- **Sum terminal potentials and elapsed ticks across all equally likely future bit strings.**
The two entries are totals, not averages: stopping early duplicates the terminal value
for all unused bits. On a hit take no further steps; a nonhit at the horizon keeps its
residual potential. This last term cannot simply be discarded.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7, Exercise 8, p. 133, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The source asks about slow directed walks. The stopped experiment here works on the
matching-history walk of a chosen binary pattern. -/
def stopped (p : List Bool) : Nat → List Bool → Nat × Nat
  | 0,h => (bank p h,0)
  | n+1,h => if p <+: h then (2^(n+1)*bank p h,0) else
      let (v,c) := stopped p n (false::h); let (w,d) := stopped p n (true::h)
      (v+w,2^(n+1)+c+d)

/-- **Before a hit the fair-step mean gain is one, and at a hit the score is a border sum.**
For a fixed finite horizon, total terminal score equals the initial score times the
number of future bit strings plus total elapsed ticks. This is an exact stopped identity:
it does not assume eventual hitting, identify a median, or invoke an infinite stopping
theorem. Upon matching the pattern its live prefixes are exactly its borders, so the
terminal score there is the bank evaluated against the pattern itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 7, Exercise 8, p. 133, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The finite potential and its terminal border correction are proved here, not stated as the
solution of the source's general directed-reachability exercise. -/
theorem accounting (p h : List Bool) (n : Nat) :
    (¬p <+: h → bank p (false::h)+bank p (true::h)=2*(bank p h+1)) ∧
    (p <+: h → bank p h=bank p p) ∧
    (stopped p n h).1=2^n*bank p h+(stopped p n h).2 := by
  have bets (a : Bool) (s u : List Bool) : reward (a::s) (false::u)+reward (a::s) (true::u)=
      2*reward s u := by
    cases a <;> by_cases good : s <+: u <;>
      simp [reward,List.cons_prefix_cons,good,pow_succ] <;> omega
  have drift (s u : List Bool) :
      bank s (false::u)+bank s (true::u)+2*reward s u=2*(bank s u+1) := by
    induction s with
    | nil => simp [bank,reward]
    | cons a s ih => simp only [bank]; have := bets a s u; omega
  have unaffected (s u v : List Bool) (len : s.length≤u.length) : bank s (u++v)=bank s u := by
    induction s with
    | nil => rfl
    | cons a s ih =>
      have pre : a::s <+: u++v ↔ a::s <+: u := by
        simp only [List.prefix_iff_eq_take]; rw [List.take_append, Nat.sub_eq_zero_of_le len]; simp
      simp [bank,reward,pre,ih (by simp at len; omega)]
  refine ⟨fun miss => by simpa [reward,miss] using drift p h,?_,?_⟩
  · rintro ⟨v,rfl⟩; exact unaffected p p v le_rfl
  · induction n generalizing h with
    | zero => simp [stopped]
    | succ n ih => by_cases hit : p <+: h
                   · simp [stopped,hit]
                   · have d : bank p (false::h)+bank p (true::h)=2*(bank p h+1) := by
                       simpa [reward,hit] using drift p h
                     have f := ih (false::h); have t := ih (true::h)
                     simp only [stopped,ite_eq_right hit,pow_succ]; nlinarith

end PatternStake
