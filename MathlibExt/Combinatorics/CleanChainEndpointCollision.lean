/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Conditional endpoint collisions in an address chain

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary tables, pp. 66–67. Vadhan discusses random
hash addresses and pair collisions. The chain conditioning and its exact endpoint counts for fully
independent addresses are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.CleanChainEndpointCollision
open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- **Clean address-chain count.** Starting at a fixed bucket, count chains of
$n$ further bucket addresses ending at the requested bucket. A chain is clean when
no two consecutive keys have the same address. Length zero has only the starting state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary tables, pp. 66–67. Vadhan studies random hash
addresses and their collisions. Here a sequence of collision checks shares adjacent keys. -/
def count : ℕ → B → B → ℕ
  | 0,i,j => if i=j then 1 else 0
  | n+1,i,j => ∑ k,if k=j then 0 else count n i k

/-- **Alternating endpoint bias on a clean chain.** For a chain started at a fixed
bucket among $q\ge2$ choices, the number of surviving address strings of length $n$
after the start is $(q-1)^n$. For any given last bucket, $q$ times its count differs
from this total by $(q-1)(-1)^n$ at the starting bucket and by $-(-1)^n$ at each other
bucket. Under independent uniform hashing, dividing these counts by the total gives
the endpoint law conditional on all consecutive distinctness tests passing. Pairwise
independence alone is not assumed to give equal mass to the strings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary tables, pp. 66–67. Vadhan defines pairwise
independent hash families and analyzes dictionary collisions. The fully independent, conditioned
chain count is proved here. -/
theorem endpoint (size : 2 ≤ Fintype.card B) (i : B) :
    let q := Fintype.card B
    (∀ n,(∑ j,count n i j)=(q-1)^n) ∧ ∀ n j,(q:ℤ)*count n i j=(q-1:ℤ)^n+
      (if i=j then (q-1:ℤ) else -1)*(-1:ℤ)^n := by
  classical
  intro q
  have step n j : count (n+1) i j+count n i j=∑ k,count n i k := by
    dsimp only [count]; rw [sum_ite]; simp only [sum_const_zero,zero_add]
    rw [show univ.filter (fun k ↦ k≠j)=univ.erase j by ext; simp]
    exact sum_erase_add _ _ (mem_univ _)
  have total n : (∑ j,count n i j)=(q-1)^n := by
    induction n with
    | zero => simp [count]
    | succ n ih =>
      have s := sum_congr (s₁ := (univ : Finset B)) rfl (fun j _ ↦ step n j)
      rw [sum_add_distrib,sum_const,nsmul_eq_mul] at s; change _+_=q*_ at s
      rw [ih] at s; rw [pow_succ]; have h : 1≤q := by omega
      have decomp : q=(q-1)+1 := by omega
      have eq := congrArg (fun v : ℕ ↦ v*(q-1)^n) decomp
      change q*(q-1)^n=((q-1)+1)*(q-1)^n at eq
      rw [add_mul,one_mul,mul_comm (q-1)] at eq; omega
  refine ⟨total,?_⟩; intro n j
  induction n with
  | zero => by_cases e : i=j <;> simp [count,e]
  | succ n ih =>
    have nat := step n j; rw [total] at nat
    have z : (count (n+1) i j:ℤ)+count n i j=((q:ℤ)-1)^n := by
      have eq := congrArg (fun t : ℕ ↦ (t:ℤ)) nat
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using eq
    rw [pow_succ,pow_succ]; linear_combination (q:ℤ)*z-ih

end MathlibExt.Combinatorics.CleanChainEndpointCollision
