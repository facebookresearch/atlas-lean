/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # An exact bit-write ledger for enumerating assignments -/

@[expose] public section
namespace CounterTolls

-- The value of a low-bit-first assignment, through `BitVec.ofBoolListLE`.
private def value (s : List Bool) : Nat := (BitVec.ofBoolListLE s).toNat

private lemma value_nil : value [] = 0 := rfl

private lemma value_cons (b : Bool) (s : List Bool) : value (b :: s) = b.toNat + 2 * value s := by
  simp [value, BitVec.ofBoolListLE, BitVec.toNat_concat]; omega

/-- **Increment in place-width order, counting changed bits and reporting overflow.**
A false low bit stops the carry. A true bit is cleared before carrying into the rest.
The empty assignment wraps immediately at zero bit cost.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. This
is a concrete ripple implementation of cycling through assignments. -/
def tick : List Bool → List Bool × Nat × Nat
  | [] => ([],0,1)
  | false::s => (true::s,1,0)
  | true::s => let (t,c,o) := tick s; (false::t,c+1,o)

/-- **Accumulate bit writes and wraps over a specified number of increments.**
Each tick retains the width. This measures only assignment updates, not the cost of
reading clauses, evaluating the verifier or physically positioning a tape head.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
source reuses the assignment space; this ledger records update work. -/
def cycle : Nat → List Bool → List Bool × Nat × Nat
  | 0,s => (s,0,0)
  | n+1,s => let (t,c,o) := tick s; let (u,d,p) := cycle n t; (u,c+d,o+p)

/-- **Endpoint populations and wraps give the exact total number of changed bits.**
After $n$ increments, the initial value plus $n$ is the final value plus a full modulus
per wrap. The write count plus the final population plus twice the number of wraps is
exactly twice $n$ plus the initial population. No assumption rules out starting partway
through the cycle, or wrapping repeatedly; the formula also covers width zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §4.2, Example 4.6, p. 78, <https://theory.cs.princeton.edu/complexity/book.pdf>. The
example establishes a space upper bound. The exact amortized bit-write identity and modular
clock for this implementation are proved here. -/
theorem ledger (n : Nat) (s : List Bool) :
    let (t,c,o) := cycle n s
    t.length=s.length ∧
    (BitVec.ofBoolListLE s).toNat+n=(BitVec.ofBoolListLE t).toNat+2^s.length*o ∧
    c+t.count true+2*o=2*n+s.count true := by
  change let (t,c,o) := cycle n s
    t.length=s.length ∧ value s+n=value t+2^s.length*o ∧ c+t.count true+2*o=2*n+s.count true
  have one (w : List Bool) :
      let (t,c,o) := tick w
      t.length=w.length ∧ value w+1=value t+2^w.length*o ∧
      c+t.count true+2*o=2+w.count true := by
    induction w with
    | nil => decide
    | cons b w ih =>
      cases b
      · simp [tick,value_cons]; omega
      · generalize h : tick w = res; obtain ⟨t,c,o⟩ := res; rw [h] at ih
        simp [tick,h,value_cons,pow_succ] at ih ⊢; grind
  induction n generalizing s with
  | zero => simp [cycle]
  | succ n ih =>
    generalize h : tick s = res; obtain ⟨t,c,o⟩ := res
    generalize j : cycle n t = out; obtain ⟨u,d,p⟩ := out
    have a := one s; rw [h] at a; have b := ih t; rw [j] at b
    simp only [cycle,h,j]; obtain ⟨len,v,z⟩ := a; obtain ⟨len',v',z'⟩ := b
    rw [len] at v'; refine ⟨len'.trans len,?_,?_⟩
    · rw [Nat.mul_add]; omega
    · omega

end CounterTolls
