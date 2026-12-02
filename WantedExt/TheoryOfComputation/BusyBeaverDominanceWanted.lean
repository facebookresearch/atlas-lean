/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.BusyBeaver
public import Mathlib.Computability.Partrec

@[expose] public section

set_option autoImplicit false

namespace Cslib.BusyBeaverDominanceWanted

open Cslib.BusyBeaver

/-- **The Busy Beaver functions dominate every computable function.** Let `S = busyBeaverSteps`
be Radó's shift function and `Σ = busyBeaverOnes` Radó's score function for two-symbol
Turing machines with `n` working states started on the blank tape. For every computable
`f : ℕ → ℕ` there is `N` such that `S(n) > f(n)` for all `n ≥ N`, and likewise
`Σ(n) > f(n)` for all sufficiently large `n`; in particular neither `S` nor `Σ`
is computable.

Source: S. Aaronson, "The Busy Beaver frontier", *ACM SIGACT News* 51(3):32–54, 2020,
`https://www.scottaaronson.com/papers/bb.pdf`, Section 1 (the machine model and the
definitions of `S` and `Σ`) and Proposition 2 with its proof; the statement for `Σ`
follows by the same construction with the final looping phase replaced by writing
further `1`s. -/
theorem_wanted busy_beaver_dominance :
    (∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n, N ≤ n → busyBeaverSteps n > f n) ∧
    ¬ Computable busyBeaverSteps ∧
    (∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n, N ≤ n → busyBeaverOnes n > f n) ∧
    ¬ Computable busyBeaverOnes

end Cslib.BusyBeaverDominanceWanted
