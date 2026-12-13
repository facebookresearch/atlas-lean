/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# A straight-line register machine over `ZMod p`

A straight-line register program over `ZMod p` is a list of updates on natural-number register
addresses: assigning a specified word, or the sum or product of two registers. `execStep` and
`execList` give its semantics. `initState` places two length-`n` input vectors in registers
`0, …, 2n - 1`, `linConv` is the linear convolution of two vectors, and `convLen` is the
radix-two transform length that fits it. They state
`Cslib.Algorithms.Lean.StateConvolutionFixedSuffix.convolution_fixedUpdateSuffix`.
-/

open scoped BigOperators

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StateConvolutionFixedSuffix

/-- **Padded transform length for linear convolution.** This is `2 ^ Nat.clog 2 (2 * n - 1)`
with truncated natural subtraction, so `convLen 0 = 1`. For $n \ge 1$ (in particular the
page's $n \ge 2$ domain) this equals $L = 2^{\lceil \log_2 (2n-1) \rceil}$, the radix-two FFT
length that fits the $2n-1$ linear-convolution coefficients, so cyclic convolution at length
$L$ has no wraparound. -/
def convLen (n : Nat) : Nat :=
  2 ^ Nat.clog 2 (2 * n - 1)

/-- **One update of a straight-line register program.** Words are elements of `ZMod p` and
registers are natural-number addresses. `const r c` assigns the word `c ∈ ZMod p` to register
`r`; `add r a b` and `mul r a b` assign the sum and product of registers `a` and `b` to
register `r`. In each constructor the target `r` comes first, then the constant `c` or the
sources `a` and `b`. `execStep` gives their meaning. -/
inductive RegUpdate (p : Nat) where
  | const : Nat → ZMod p → RegUpdate p
  | add : Nat → Nat → Nat → RegUpdate p
  | mul : Nat → Nat → Nat → RegUpdate p

/-- **Semantics of one register update.** Applies a single `RegUpdate` to a register state
`s : ℕ → ZMod p`, reading all operands from the original state. `const r c` sets register `r`
to `c`; `add r a b` sets register `r` to `s a + s b`; `mul r a b` sets register `r` to
`s a * s b`, with sums and products in `ZMod p`. Every other register keeps its value
(`Function.update`). -/
def execStep {p : Nat} (s : Nat → ZMod p) : RegUpdate p → (Nat → ZMod p)
  | .const r c => Function.update s r c
  | .add r a b => Function.update s r (s a + s b)
  | .mul r a b => Function.update s r (s a * s b)

/-- **Semantics of a straight-line register program.** Folds `execStep` over the update list,
starting from the given register state. -/
def execList {p : Nat} (s : Nat → ZMod p) (prog : List (RegUpdate p)) : Nat → ZMod p :=
  prog.foldl execStep s

/-- **Index bound for the second input block.** If `r` is at or past `n` but below `2 * n`,
then `r - n` is a valid index into a length-`n` vector. Used by `initState`. -/
theorem sub_lt_of_not_lt_of_lt_two_mul {r n : Nat} (h : ¬ r < n) (h2 : r < 2 * n) :
    r - n < n := by
  omega

/-- **Initial register state holding both inputs.** Registers $0$ to $n-1$ hold the entries of
$u$, registers $n$ to $2n-1$ hold the entries of $v$, and every other register holds zero. -/
def initState {n p : Nat} (u v : Fin n → ZMod p) : Nat → ZMod p :=
  fun r =>
    if h : r < n then u ⟨r, h⟩
    else if h2 : r < 2 * n then v ⟨r - n, sub_lt_of_not_lt_of_lt_two_mul h h2⟩ else 0

/-- **Linear convolution coefficient.** For length-$n$ vectors $u, v$ over `ZMod p` and
$0 \le k \le 2n-2$, this is $(u*v)_k = \sum_{i+j=k} u_i v_j$. -/
def linConv {n p : Nat} (u v : Fin n → ZMod p) (k : Fin (2 * n - 1)) : ZMod p :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val + j.val = k.val then u i * v j else 0

end Cslib.Algorithms.Lean.StateConvolutionFixedSuffix
