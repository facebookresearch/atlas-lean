/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1080
-/
module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted
public import MathlibExt.GraphTheory.ErdosProblem1080

@[expose] public section

namespace MathlibExt.GraphTheory.ErdosProblem1080Wanted

/-! Source record `FC-ErdosProblem1080`, ported from FormalConjectures
`ErdosProblems/1080.lean` (`def IsBipartition`, `theorem erdos_1080`) and
checked against erdosproblems.com/1080. The historical positive proposition
is preserved as `mainPositive` (disproved); its negation is the unregistered
companion `disprovedMain`. Status: resolved false (De Caen–Székely;
formalized in Lean). -/

/-- Its disproof (companion). -/
def disprovedMain : Prop := ¬ mainPositive

end MathlibExt.GraphTheory.ErdosProblem1080Wanted
