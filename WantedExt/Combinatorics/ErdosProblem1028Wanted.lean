/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1028.lean` (google-deepmind/formal-conjectures, commit
62f56e8e4dab933a720f649721875c478b0ecf1c):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

/-
# Erdős Problem 1028
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.ErdosProblem1028LowerBoundMatchHolds
public import MathlibExt.Combinatorics.ErdosProblem1028UpperBoundHolds
public import MathlibExt.Combinatorics.ErdosProblem1028LinearLowerBoundHolds

@[expose] public section

open Filter
open scoped Asymptotics

namespace MathlibExt.Combinatorics.ErdosProblem1028Wanted

/-! Source record `FC-ErdosProblem1028`, ported from FormalConjectures
`ErdosProblems/1028.lean` (`def imbalance`, `noncomputable def H`,
`theorem erdos_1028`, `lower_bound`, `upper_bound`, `erdos_spencer`) and
checked against erdosproblems.com/1028. Upstream `≪`/`≫` is restated as
`=O[atTop]` (Vinogradov notation is absent here). The four conjoined
bounds are split into separate targets. -/

end MathlibExt.Combinatorics.ErdosProblem1028Wanted
