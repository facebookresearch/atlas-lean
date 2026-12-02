/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST

/-! # The terminal MST approximation guarantee for metric Steiner trees

The costs and trees are defined in `CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST`.
-/

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)

/-- **The terminal MST is a 2-approximation for metric Steiner tree.** For a nonempty terminal
set in a finite complete graph with metric costs, a terminal MST and a minimum Steiner tree
exist. Every terminal MST costs at most twice any feasible Steiner tree, in particular twice an
optimal one.

Williamson and Shmoys, *The Design of Approximation Algorithms*, Exercise 2.5(a), printed p. 59. -/
public theorem_wanted Costs.terminalMST_two_approx {V : Type*} [Fintype V]
    (d : Costs V) (R : Finset V) (hR : R.Nonempty)
    (htriangle : ∀ x y z, d.weight x z ≤ d.weight x y + d.weight y z) :
    (∃ T : SimpleGraph R, IsMinimumSpanningTree (d.completeEdgeWeight R) T) ∧
    (∃ (S : Finset V) (U : SimpleGraph S), d.IsMinimumSteinerTree R U) ∧
    ∀ (T : SimpleGraph R), IsMinimumSpanningTree (d.completeEdgeWeight R) T →
      ∀ (S : Finset V) (U : SimpleGraph S), R ⊆ S → U.IsTree →
        d.graphCost T ≤ 2 * d.graphCost U

end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
