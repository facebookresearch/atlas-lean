/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Domains.Biology.PopulationGenetics.Classical.StationaryCumulants

/-!
# Stationary cumulants under pure pleiotropy

Selection acts on additive negative log-fitness; the additive trait is neutral.

This module re-exports the proved statement, and the definitions that moved with it, from
`Domains.Biology.PopulationGenetics.Classical.StationaryCumulants`, along with its other imports
`Batteries.Util.ProofWanted` and `Mathlib.MeasureTheory.Integral.DominatedConvergence`.
-/
