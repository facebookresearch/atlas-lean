/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean` (Axiomatic-AI/AxQM, branch `independent`,
commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portion is the statement of `orderFinding_good_units_card_ge`, with its context
(`open Finset`, `open ZMod`), and its docstring, which AxQM states, without proof, as
`ZMod.orderFinding_good_units_card_ge`. Changes made: as a wanted statement, the theorem was renamed
into the namespace `MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted`, whose full name it
keeps here, and its docstring gained a `Source:` paragraph; the proof is new. The attribution
notices of AxQM's NOTICE file that pertain to this statement are reproduced in
`WantedExt/Sources/AxQM.md`.
-/
module

public import CSLibExt.Algorithms.Quantum.Shor.OrderToFactorProbability
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Positivity

/-!
# The corrected order-finding bound on good units

Let `N > 1` be odd with `m` distinct prime factors, and call a unit `x` modulo `N` good when its
order `r` is even and `x ^ (r / 2) ≠ -1`. `orderFinding_good_units_card_ge` states, in natural
numbers, `(2 ^ (m - 1) - 1) * φ(N) ≤ 2 ^ (m - 1) * #{good units}`. It follows from
`Cslib.Shor.card_units_good_for_factoring_ge`, which bounds the number of good units below by
`(1 - 1 / 2 ^ (m - 1)) * φ(N)` in the real numbers, on multiplying by `2 ^ (m - 1)`.

The theorem keeps the full name, the statement and the docstring that it had as a wanted
statement, so that the page and the docstring digest keyed by that name still apply.

## Main results

* `MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted.orderFinding_good_units_card_ge`:
  the corrected bound.
-/

namespace MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted

section
open Finset
open ZMod
-- The wanted statement assumes `1 < N`, which the theorem keeps; the proof does not use it.
set_option linter.unusedVariables false in
/-- **Corrected Nielsen & Chuang Theorem 5.3 (= Theorem A4.13), as a cardinality bound.**

`(2 ^ (m - 1) - 1) * φ(N) ≤ 2 ^ (m - 1) * #{good units}`.

Interpreting the uniform choice of a random unit, the probability of drawing a good unit is
`#{good}/φ(N) ≥ 1 - 1/2^{m-1}`. (Nielsen & Chuang print `1 - 1/2^m`; that bound is an erratum.)

Source: Nielsen and Chuang, *Quantum Computation and Quantum Information*, Theorem 5.3;
formalized by Axiomatic AI as `ZMod.orderFinding_good_units_card_ge` in
`AxQM/ToMathlib/RingTheory/ZMod/OrderFinding.lean` (Axiomatic-AI/AxQM, branch `independent`,
2ccf167; difficulty band moderate).
-/
public theorem orderFinding_good_units_card_ge
    {N : ℕ} [NeZero N] (hN : Odd N) (hN1 : 1 < N) :
    (2 ^ (N.primeFactors.card - 1) - 1) * N.totient ≤
      2 ^ (N.primeFactors.card - 1) *
        #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} := by
  have h := Cslib.Shor.card_units_good_for_factoring_ge hN
  rw [ZMod.card_units_eq_totient] at h
  -- Multiply the real bound `(1 - 1 / 2 ^ (m - 1)) * φ(N) ≤ #{good units}` by `2 ^ (m - 1)`.
  have hpos : (0 : ℝ) < 2 ^ (N.primeFactors.card - 1) := by positivity
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, mul_sub, mul_one, mul_one_div_cancel hpos.ne'] at hmul
  have hone : 1 ≤ 2 ^ (N.primeFactors.card - 1) := Nat.one_le_two_pow
  exact_mod_cast (show (((2 ^ (N.primeFactors.card - 1) - 1) * N.totient : ℕ) : ℝ) ≤
      ((2 ^ (N.primeFactors.card - 1) *
        #{x : (ZMod N)ˣ | Even (orderOf x) ∧ x ^ (orderOf x / 2) ≠ -1} : ℕ) : ℝ) by
    push_cast [Nat.cast_sub hone]
    exact hmul)
end

end MathlibExt.QuantumInformation.NielsenChuang.Chapter5Wanted
