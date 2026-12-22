/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Distances in the recursive binary Hanoi encoding -/

@[expose] public section
namespace HanoiShell

/-- **Expand a binary word by placing the first symbol between two copies of the expanded tail.**
The empty source has empty expansion. For two sources of equal length, a difference at the
head contributes once to `dist` of their expansions, while each difference already present in
the expanded tails contributes twice.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the exercise's expansion, specialized to two letters. -/
def expand : List Bool → List Bool
  | [] => [] | b::s => expand s ++ b::expand s

/-- **Count unequal aligned letters, stopping when either input ends.**
Only pairs of expansions of equal-length sources are used in the distance theorem, so
stopping on a short input does not discard any unmatched suffix in that theorem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This statistic is applied here to compare two words from the exercise. -/
def dist : List Bool → List Bool → Nat
  | a::s,b::t => (a ^^ b).toNat + dist s t
  | _,_ => 0

/-- **Decode a distance by flipping successive source letters according to its low bits.**
The procedure discards bits above the source length. The shell theorem restricts the
requested distance to the entire attainable interval, where no high bits are discarded.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This inverts the weighted distance induced by the duplication rule. -/
def decode : List Bool → Nat → List Bool
  | [],_ => [] | a::s,k => (a ^^ decide (k%2=1)) :: decode s (k/2)

/-- **Every distance in the full range has exactly one equal-length source realizing it.**
Fix a center of length $n$. From zero through $2^n-1$, each shell consists of just the
expansion of the decoded source; no larger distance occurs between equal-length sources.
Consequently a distance identifies the other source from the center, not just the number
of source positions where it differs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, p. 12, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the expansion length. The binary shell parametrization and its inverse
are proved here. -/
theorem shells (s : List Bool) :
    (∀ k < 2^s.length, (decode s k).length=s.length ∧ dist (expand s) (expand (decode s k))=k) ∧
    ∀ t, t.length=s.length → let k := dist (expand s) (expand t)
      k < 2^s.length ∧ decode s k=t := by
  have append (x y v w : List Bool) (e : x.length=y.length) :
      dist (x++v) (y++w)=dist x y+dist v w := by
    induction x generalizing y with
    | nil => cases y <;> simp_all [dist]
    | cons a x ih => cases y <;> simp_all [dist,Nat.add_assoc]
  have len (a : List Bool) : (expand a).length+1=2^a.length := by
    induction a <;> simp [expand,pow_succ]; omega
  have step (a b : Bool) (u v : List Bool) (eq : u.length=v.length) :
      dist (expand (a::u)) (expand (b::v))=2*dist (expand u) (expand v)+(a ^^ b).toNat := by
    have h : (expand u).length=(expand v).length := by
      have hu := len u; rw [eq] at hu; have hv := len v; omega
    rw [expand,expand,append _ _ _ _ h,dist]; omega
  induction s with
  | nil => simp [decode,expand,dist]
  | cons a s ih =>
    constructor
    · intro k h; have h' : k/2<2^s.length := by simp [pow_succ] at h; omega
      obtain ⟨l,r⟩ := ih.1 _ h'; simp only [decode,List.length_cons,l,true_and]
      rw [step _ _ _ _ l.symm,r]; by_cases z : k%2=1 <;> cases a <;> simp [z] <;> omega
    · intro t l; cases t with
      | nil => simp at l
      | cons b t =>
        have eq : t.length=s.length := by simpa using l
        obtain ⟨bd,inv⟩ := ih.2 t eq
        have half (n : Nat) : (2*n+1)/2=n := by omega
        rw [step _ _ _ _ eq.symm]; dsimp only; cases a <;> cases b <;>
          simp [pow_succ,decode,inv,half] <;> omega

end HanoiShell
