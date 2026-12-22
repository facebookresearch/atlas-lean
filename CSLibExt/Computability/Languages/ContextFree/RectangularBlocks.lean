/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.Pumping
import Mathlib.Tactic

/-! # Equal row width and row count -/

@[expose] public section

namespace RectangularBlocks

/-- **Repeat a row whose payload length equals the number of rows.**
A row begins with the marker false and contains $n$ copies of true. Concatenate $n$ such
rows. For $n=0$ the resulting word is empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.10, pp. 135–136, last displayed language,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the binary
encoding of the displayed language in the exercise. -/
def word (n : Nat) : List Bool := (List.replicate n (false :: List.replicate n true)).flatten

/-- **Row counts and attainable word lengths.**
The word with $n$ rows has length $n(n+1)$ and exactly $n$ occurrences of its marker.
Thus the row count can be recovered from the word, including in the empty case.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.10, pp. 135–136, last displayed language,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These are counting
properties of the exercise's words proved here. -/
theorem profile (n : Nat) : (word n).length = n*(n+1) ∧ (word n).count false = n := by
  refine ⟨by simp [word],?_⟩
  have count (u : List Bool) (k : Nat) :
      (List.replicate k u).flatten.count false = k*u.count false := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.replicate_succ,ih,Nat.succ_mul,Nat.add_comm]
  simp [word,count,List.count_replicate]

private theorem gap {n k δ : Nat} (pos : 0 < δ) (small : δ ≤ n) :
    n*(n+1)+δ ≠ k*(k+1) := by
  intro he; rcases le_or_gt k n with h | h
  · have := Nat.mul_le_mul h (Nat.add_le_add_right h 1); omega
  · have := Nat.mul_le_mul (show n+1 ≤ k by omega) (show n+2 ≤ k+1 by omega); nlinarith

/-- **The rectangular-block language is not context-free.**
No context-free grammar generates exactly the words $(ab^n)^n$ over two distinct letters.
At a positive pumping length $p$, pumping up a legal decomposition of the $p$-row word
increases its length by at least one and at most $p$, which misses every attainable length.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Exercise 3.10, pp. 135–136, last displayed language,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. Non-context-freeness
is posed by the exercise. The length-gap proof is supplied here. -/
theorem not_context_free : ¬Language.IsContextFree (Set.range word : Language Bool) := by
  intro h
  obtain ⟨p,hp,pump⟩ := Cslib.Language.IsContextFree.pumping h
  have size := (profile p).1
  obtain ⟨u,v,x,y,z,e,nz,bound,all⟩ := pump (word p) ⟨p,rfl⟩ (by nlinarith)
  obtain ⟨k,ek⟩ := all 2
  have len := congrArg List.length e
  have newlen := congrArg List.length ek
  simp only [List.length_append] at len bound
  simp [List.replicate_succ,List.length_append,(profile k).1] at newlen
  have add : 0 < v.length+y.length := by by_contra! no; simp_all
  exact gap (n := p) (k := k) add (by omega : v.length+y.length ≤ p) (by omega)

end RectangularBlocks
