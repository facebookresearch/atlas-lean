/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Scheduling.SingleMachine.CompletionTime
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

open scoped BigOperators

namespace Cslib.Scheduling.SingleMachine

/-- For a schedule `σ` containing every job exactly once, with real processing times `p j ≥ 0`,
all jobs available at time `0`, and sequential execution from time `0` without idle time or
preemption, the total completion time is `∑ k = 1, …, n, (n - k + 1) * p jₖ`, where
`n = σ.length`. The left side uses unit job weights; the right side uses zero-based positions
`i : Fin σ.length`, so its coefficient is `σ.length - i.val`.

Source: N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of
Leeds, 2004/2005, Handout 2, "Single machine problems", Section 1, pp. 1–2:
https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf. -/
public theorem_wanted totalWeightedCompletionTime_one_eq_sum_position {J : Type*} [Fintype J]
    [DecidableEq J] (p : J → ℝ) (σ : List J) (hp : ∀ j, 0 ≤ p j) (hσ : IsSchedule σ) :
    totalWeightedCompletionTime p (fun _ => 1) σ =
      ∑ i : Fin σ.length, ((σ.length - i.val : ℕ) : ℝ) * p (σ.get i)

end Cslib.Scheduling.SingleMachine
