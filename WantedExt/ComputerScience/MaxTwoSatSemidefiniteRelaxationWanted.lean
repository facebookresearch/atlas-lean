/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation
public import CSLibExt.Complexity.NPComplete.MaxTwoSatDefs
public import MathlibExt.Combinatorics.Optimization.GoemansWilliamsonConstant
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import CSLibExt.ComputerScience.MaxTwoSatSemidefiniteRelaxation

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation

open scoped BigOperators NNReal
open Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson (polarity)

/-- An ε-optimal family is feasible and has objective at least `Z_SDP - ε`. -/
def EpsilonOptimal (F : MaxTwoSatInstance) (w : Fin F.2.1.length → ℝ≥0)
    (ε : ℝ) (v : Option (Fin F.1) → EuclideanSpace ℝ (Fin (F.1 + 1))) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ relaxationValue F w - ε ≤ vectorObjective F w v

end MetaMathlibExt.Complexity.NPComplete.MaxTwoSat.Relaxation
