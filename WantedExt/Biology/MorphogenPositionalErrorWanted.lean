/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MorphogenGradient
public import Mathlib.Order.Monotone.Defs
public import Domains.Biology.MorphogenPositionalError

@[expose] public section

namespace WantedExt.Biology.MorphogenPositionalErrorWanted

open MathlibExt.Biology.Dynamics.MorphogenGradient

/-- For all real `D`, `k`, `j`, `α` and `x`, the positional error `positionalError D k j α x`
equals `√(α c(x)) / |-c(x) / λ|`, where `c = profile D k j` and `λ = decayLength D k`. -/
theorem positionalError_eq_slope (D k j α x : ℝ) :
    positionalError D k j α x =
      Real.sqrt (α * profile D k j x) / |-profile D k j x / decayLength D k| := by
  rw [positionalError, (hasDerivAt_profile D k j x).deriv]

end WantedExt.Biology.MorphogenPositionalErrorWanted
