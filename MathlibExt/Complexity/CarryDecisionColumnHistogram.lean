/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # The decisive column in a binary carry query -/

@[expose] public section
namespace CarryColumn

/-- **Inspect paired operand bits from most significant to least significant.**
Equal bits decide the outgoing carry, while unequal bits transmit the carry from below.
None means that the entire block propagates the external carry. Report both the number
of skipped unequal columns and the decision when one exists.

Source: T. G. Draper, S. A. Kutin, E. M. Rains and K. M. Svore, *A logarithmic-depth quantum
carry-lookahead adder*, [arXiv:quant-ph/0406142v1](https://arxiv.org/pdf/quant-ph/0406142v1)
(2004), §2.2 and Figures 1–2, pp. 3–4, for the classical carry-lookahead rule: equal bits
generate or kill the carry, unequal bits pass the incoming carry on. This scan applies the
rule to a block read from its most significant column. -/
def find : List (Bool × Bool) → Nat × Option Bool
  | [] => (0,none)
  | (a,b)::w => if a=b then (0,some a) else let (k,d) := find w; (k+1,d)

/-- **Interpret a most-significant-first bit string as a natural number.**
The head has place value two to the length of the tail. High zeroes contribute no value
but still determine the width of the fixed-width carry experiment.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.5, binary addition, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This is the binary
convention for the operand words, here read in the opposite order from a low-bit-first tape
implementation. -/
def value : List Bool → Nat
  | [] => 0 | b::w => b.toNat*2^w.length+value w

/-- **Enumerate all pairs of binary words of one fixed width by aligned columns.**
The four first-column possibilities each admit the same set of remaining blocks. By
`mem_blocks_iff` and `nodup_blocks` the list contains every pair of width-$n$ words exactly
once; read probabilistically, its uniform measure is the law of two independent uniform
operands.

This enumeration is defined here. -/
def blocks : Nat → List (List (Bool × Bool))
  | 0 => [[]] | n+1 => [(false,false),(false,true),(true,false),(true,true)].flatMap
      (fun p => (blocks n).map (p::·))

/-- **`blocks n` contains exactly the blocks of width `n`.** A list of column pairs belongs to
`blocks n` exactly when it has `n` columns. -/
theorem mem_blocks_iff (n : Nat) (u : List (Bool × Bool)) : u ∈ blocks n ↔ u.length = n := by
  induction n generalizing u with
  | zero => cases u <;> simp [blocks]
  | succ n ih =>
    cases u with
    | nil => simp [blocks]
    | cons p v => obtain ⟨a, b⟩ := p; cases a <;> cases b <;> simp [blocks, ih]

/-- **`blocks n` has no repeated entries.** -/
theorem nodup_blocks (n : Nat) : (blocks n).Nodup := by
  induction n with
  | zero => simp [blocks]
  | succ n ih =>
    rw [blocks, List.nodup_flatMap]
    refine ⟨fun _ _ => ih.map List.cons_injective, ?_⟩
    refine List.Nodup.pairwise_of_forall_ne (by decide) fun p _ q _ hpq => ?_
    rw [Function.onFun, List.disjoint_left]; intro _ h1 h2
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 h1; obtain ⟨w, -, h⟩ := List.mem_map.1 h2
    exact hpq (List.cons.inj h).1.symm

/-- **`blocks n` has $4^n$ entries.** -/
theorem length_blocks (n : Nat) : (blocks n).length = 4 ^ n := by
  induction n <;> simp_all [blocks, pow_succ]; omega

/-- **The first equal column determines the carry and has an exact position histogram.**
With $n$ columns and a specified output bit, a decision after skipping $k<n$ columns has
$2^k4^{n-k-1}$ possible paired operands. A further $2^n$ blocks never decide. In all
cases feeding in the external carry gives precisely overflow of the sum of the two
fixed-width numbers and that input bit.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
Chapter 4, Exercise 4.5, binary addition, p. 154,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>, for binary
addition; T. G. Draper, S. A. Kutin, E. M. Rains and K. M. Svore, *A logarithmic-depth quantum
carry-lookahead adder*, [arXiv:quant-ph/0406142v1](https://arxiv.org/pdf/quant-ph/0406142v1)
(2004), §2.2 and Figures 1–2, pp. 3–4, for the classical carry-lookahead rule that the most
significant equal column decides the outgoing carry and an all-unequal block passes on the
incoming one. The two counts are derived here for paired operands, not as a new adder-size
theorem. -/
theorem histogram (w : List (Bool × Bool)) (carry b : Bool) (n k : Nat) :
    ((find w).2.getD carry=true ↔
      2^w.length ≤ value (w.map Prod.fst)+value (w.map Prod.snd)+carry.toNat) ∧
    ((blocks n).filter (fun u => (find u).2.isNone)).length=2^n ∧
    ((blocks n).filter (fun u => decide (find u=(k,some b)))).length=
      (if k<n then 2^k*4^(n-k-1) else 0) := by
  have cap (s : List Bool) : value s<2^s.length := by
    induction s with | nil => decide | cons a s ih => cases a <;> simp [value,pow_succ] <;> omega
  have out (s : List (Bool × Bool)) : (find s).2.getD carry=true ↔
      2^s.length ≤ value (s.map Prod.fst)+value (s.map Prod.snd)+carry.toNat := by
    induction s with
    | nil => cases carry <;> decide
    | cons p s ih =>
      obtain ⟨a,c⟩ := p; have l := cap (s.map Prod.fst); have r := cap (s.map Prod.snd)
      cases a <;> cases c <;> cases carry <;> simp_all [find,value,pow_succ] <;> omega
  have sz (m : Nat) : (blocks m).length=4^m := by
    induction m <;> simp_all [blocks,pow_succ]; omega
  have idle (m : Nat) : ((blocks m).filter (fun u => (find u).2.isNone)).length=2^m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [blocks,List.filter_map,Function.comp_def,find,ih,pow_succ]; omega
  have count (m j : Nat) : ((blocks m).filter (fun u => decide (find u=(j,some b)))).length=
      (if j<m then 2^j*4^(m-j-1) else 0) := by
    induction m generalizing j with
    | zero => cases j <;> simp [blocks,find]
    | succ m ih => cases j with
      | zero => cases b <;> simp [blocks,find,List.filter_map,Function.comp_def,sz]
      | succ j =>
        have rec' (u : List (Bool × Bool)) :
            (((find u).1+1,(find u).2)=(j+1,some b)) ↔ find u=(j,some b) := by
          cases e : find u; simp
        by_cases h : j<m <;>
          simp [blocks,List.filter_map,Function.comp_def,find,rec',ih,h,pow_succ]; ring
  exact ⟨out w,idle n,count n k⟩

end CarryColumn
