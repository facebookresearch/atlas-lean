/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Addressing the stream of complete Fibonacci word blocks -/

@[expose] public section
namespace FibStream

/-- **The pair of consecutive finite words held by the printer.**
The initial words are the singleton bits zero and one. The next word appends the newer
word to the older one. The stream prints each completed block in order, not just a limit
of successively nested single blocks.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This implements the
block order and concatenation in the exercise. -/
def blocks : Nat → List Bool × List Bool
  | 0 => ([false],[true])
  | n+1 => let (u,v) := blocks n; (v,u++v)

/-- **Compute the length of one block without materializing its bits.**
Lengths start at one for each of the first two blocks. These integers suffice for deciding
which half of a recursively concatenated block contains an offset.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The length
recursion follows from the exercise's block construction. -/
def width : Nat → Nat | 0 | 1 => 1 | n+2 => width n+width (n+1)

/-- **Read one bit inside a block by recursively translating the offset.**
For an offset in the older piece recurse two indices back; otherwise subtract its width
and recurse one index back. An out-of-range offset returns none, not a default bit.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
random-access refinement of the printing task. -/
def bit : Nat → Nat → Option Bool
  | 0,i => if i=0 then some false else none
  | 1,i => if i=0 then some true else none
  | n+2,i => if i < width n then bit n i else bit (n+1) (i-width n)

/-- **Locate a global offset using only consecutive block lengths.**
Starting at block $b$, skip complete blocks until the offset fits. Fuel zero means the
search stops without a result. The block values themselves are not enumerated.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This supplies an
address procedure for the concatenated target stream. -/
def locate : Nat → Nat → Nat → Option (Nat × Nat)
  | 0,_,_ => none
  | k+1,b,i => if i<width b then some (b,i) else locate k (b+1) (i-width b)

/-- **Concatenate a consecutive range of finished blocks.**
The start and block count specify a finite slice of the output stream.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This models the
already printed part of the exercise's sequence. -/
def printed (b k : Nat) := ((List.range k).map fun j => (blocks (b+j)).1).flatten
private theorem splice (b k : Nat) : printed b (k+1)=(blocks b).1++printed (b+1) k := by
  simp [printed,List.range_succ_eq_map,List.map_map,Function.comp_def,
    Nat.add_comm,Nat.add_left_comm]

/-- **A located bit is stable after printing the indicated prefix of blocks.**
For every global offset $i$, a budget of $i+1$ blocks suffices because every block is
nonempty. The address names a bit that agrees with every later prefix of printed blocks.
Within a block the recursive read is exactly list indexing, including its bounds check.
The first $k$ blocks together have length $W_{k+1}-1$, with $W_0=W_1=1$.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, Exercise 3(e), p. 17,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
requests a standard tape printer. These are the indexing and prefix stability facts for its
data stream, not an implementation of tape movement. -/
theorem stable (i : Nat) :
    (∀ b j, bit b j=(blocks b).1[j]?) ∧ (∀ k, (printed 0 k).length+1=width (k+1)) ∧
    ∃ b j, locate (i+1) 0 i=some (b,j) ∧ j<width b ∧
      ∀ k, i<k → (printed 0 k)[i]?=bit b j := by
  have sizes (n : Nat) : (blocks n).1.length=width n ∧ (blocks n).2.length=width (n+1) := by
    induction n with | zero => decide | succ n ih => simp [blocks,width,ih]
  have pos (n : Nat) : 0<width n := by induction n using width.induct <;> simp_all [width]
  have readBit (b j) : bit b j=(blocks b).1[j]? := by
    induction b using width.induct generalizing j with
    | case1 => cases j <;> simp [bit,blocks]
    | case2 => cases j <;> simp [bit,blocks]
    | case3 b il ir =>
      change _=((blocks b).1++(blocks b).2)[j]?; rw [bit]
      by_cases h : j<width b
      · simpa [h,List.getElem?_append,sizes] using il j
      · simpa [h,List.getElem?_append,sizes,blocks] using ir (j-width b)
  have sum (b k : Nat) : (printed b k).length+width (b+1)=width (b+k+1) := by
    induction k generalizing b with
    | zero => simp [printed]
    | succ k ih =>
      rw [splice,List.length_append,(sizes b).1]
      have h := ih (b+1)
      rw [show width (b+1+1)=width b+width (b+1) from rfl] at h
      rw [show b+(k+1)+1=b+1+k+1 by omega]; omega
  have find (k b j : Nat) (h : j<k) : ∃ v t, locate k b j=some (v,t) ∧ t<width v ∧
      ∀ f, k ≤ f → (printed b f)[j]?=bit v t := by
    induction k generalizing b j with
    | zero => omega
    | succ k ih =>
      by_cases fit : j<width b
      · refine ⟨b,j,by simp [locate,fit],fit,?_⟩; intro f le; cases f with
        | zero => omega
        | succ f => rw [splice,readBit]; simp [List.getElem?_append,sizes,fit]
      · have small : j-width b<k := by have := pos b; omega
        obtain ⟨v,t,e,hv,ok⟩ := ih (b+1) (j-width b) small
        refine ⟨v,t,by simp [locate,fit,e],hv,?_⟩; intro f le; cases f with
        | zero => omega
        | succ f => rw [splice]; simpa [List.getElem?_append,sizes,fit] using ok f (by omega)
  obtain ⟨b,j,h,hj,g⟩ := find (i+1) 0 i (by omega)
  exact ⟨readBit,by simpa [width] using sum 0,b,j,h,hj,fun k hk => g k hk⟩

end FibStream
