/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/419.lean` (google-deepmind/formal-conjectures, commit
0b434969fc19920d230197c53a5f7313353012ff):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 419
-/
module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.UniformSpace.Real
public import Batteries.Util.ProofWanted

@[expose] public section

open Filter
open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.ErdosProblem419Wanted

/-! Source record `FC-ErdosProblem419`, ported from FormalConjectures
`ErdosProblems/419.lean` (`theorem erdos_419`) and checked against
erdosproblems.com/419. `σ` is Mathlib's divisor-sum notation;
`MapClusterPt` is Mathlib's. The upstream answer wrapper is dropped.
Status: the Erdős Problems record (page read 10 December 2026, in a stored copy of 28 November 2026)
reports that $1$ and the numbers $1 + 1/k$ for $k \ge 1$ are the only limit points; see the
docstring of `conjecture_holds`. -/

/-- The factorial divisor-count ratio. -/
noncomputable def factorialDivisorRatio (n : ℕ) : ℝ :=
  (σ 0 (n + 1).factorial : ℝ) / (σ 0 n.factorial : ℝ)

/-- The set $\{1\} \cup \{1 + 1/k : k \ge 1\}$. The Erdős Problems record for Problem 419 asks for
"the set of limit points of $\frac{\tau((n+1)!)}{\tau(n!)}$" and records that Erdős and Graham noted
these limit points, and that "Mehtaab Sawhney has shared the following simple argument that proves
that the above limit points are in fact the only ones", adding that this "had already been proved,
with essentially the same argument, by Erdős, Graham, Ivić, and Pomerance [EGIP96]"
(erdosproblems.com/419, page read 10 December 2026, in a stored copy of 28 November 2026). -/
def limitPointSet : Set ℝ :=
  {1} ∪ {x | ∃ k : ℕ, 1 ≤ k ∧ x = 1 + 1 / (k : ℝ)}

/-- The ratio's limit points are exactly the harmonic staircase. -/
def conjecture : Prop :=
  {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet

/--
**Limit points of $\tau((n+1)!)/\tau(n!)$.**

The statement that, with $\tau(n)$ the number of divisors of $n$, the limit points of
$\tau((n+1)!)/\tau(n!)$ are exactly $1$ and the numbers $1 + 1/k$ for $k \ge 1$. The Erdős Problems
record for Problem 419 records that "Mehtaab Sawhney has shared the following simple argument that
proves that the above limit points are in fact the only ones", adding that this "had already been
proved, with essentially the same argument, by Erdős, Graham, Ivić, and Pomerance [EGIP96]"
(erdosproblems.com/419, page read 10 December 2026, in a stored copy of 28 November 2026).

Source: Erdos Problems #419, https://www.erdosproblems.com/419; formal-conjectures erdos_419,
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/419.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem419`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem419Wanted
