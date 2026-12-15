/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Probabilities of bounded Poisson partial sums

For independent Poisson counts `n m` of means `μ m` (the increments of the running maximum of a
vector `e`), the probability that every partial sum `n 0 + ⋯ + n m` is at most `m`. It is the
common value of the limiting joint distribution functions of the slowest first-passage times and
of the logarithmic arrival times of a unit-rate Poisson process.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open Finset

/-- **Running maximum.** For a vector `e : Fin (k + 1) → ℝ` and an index `m`, the maximum of the
entries `e m'` with `m' ≤ m`.

Source: derived here. -/
noncomputable def runningMax {k : ℕ} (e : Fin (k + 1) → ℝ) (m : Fin (k + 1)) : ℝ :=
  (univ.filter (· ≤ m)).sup' ⟨0, by simp⟩ e

/-- **Increments of a running maximum.** For a vector `e : Fin (k + 1) → ℝ`, the increment
`runningMax e m - runningMax e (m - 1)` of its running maximum at `m`, where the running maximum
before index `0` is `0`.

Source: derived here. -/
noncomputable def poissonIncrement {k : ℕ} (e : Fin (k + 1) → ℝ) (m : Fin (k + 1)) : ℝ :=
  runningMax e m - if h : m.val = 0 then 0 else runningMax e ⟨m.val - 1, by omega⟩

open Classical in
/-- **Probability of bounded Poisson partial sums.** For a vector `e : Fin (k + 1) → ℝ`, the sum
over count vectors `n : Fin (k + 1) → Fin (k + 1)` whose partial sums satisfy
`n 0 + ⋯ + n m ≤ m` for every `m` of the product of the Poisson probabilities
`exp (-μ m) μ m ^ n m / (n m)!`, where `μ = poissonIncrement e`. For nonnegative `e` it is the
probability that independent Poisson counts of means `μ m` have all these partial sums bounded.

Source: derived here. -/
noncomputable def poissonCountProb (k : ℕ) (e : Fin (k + 1) → ℝ) : ℝ :=
  ∑ n ∈ (univ : Finset (Fin (k + 1) → Fin (k + 1))).filter
      (fun n => ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), (n m' : ℕ) ≤ m),
    ∏ m, Real.exp (-poissonIncrement e m) * poissonIncrement e m ^ (n m : ℕ) /
      ((n m : ℕ).factorial : ℝ)

end WantedExt.Biology.SlowestFirstPassageWanted
