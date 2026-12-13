/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Poisson-type degree distributions

The equation `ψ' = α ψ^κ` for the probability generating function `ψ` of a degree law on `ℕ`, which
singles out the degree laws whose configuration-model epidemics have an exact pairwise closure.

Source: I. Z. Kiss, E. Kenah and G. A. Rempała, "Necessary and sufficient conditions for exact
closures of epidemic equations on configuration model networks", Journal of Mathematical Biology
(2023), Eqs. (17)–(19), https://doi.org/10.1007/s00285-023-01967-9.
-/

@[expose] public section

namespace WantedExt.Biology.PoissonTypeDegreeDistributionsWanted

open MeasureTheory MathlibExt.Probability

/-- The degree-law PGF solves `ψ' = α ψ^κ` on `[0,1]`, using derivatives within that interval
at its endpoints. Positivity of `α` and nonnegativity of `κ` are imposed in the characterization. -/
def PoissonType (ν : Measure ℕ) (α κ : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt (pgf id ν) (α * (pgf id ν u) ^ κ) (Set.Icc (0 : ℝ) 1) u

end WantedExt.Biology.PoissonTypeDegreeDistributionsWanted
