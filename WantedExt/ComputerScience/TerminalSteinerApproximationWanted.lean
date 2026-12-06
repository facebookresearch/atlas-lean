/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)

/-- **The terminal MST is a 2-approximation for metric Steiner tree.** On a finite
ambient vertex set with nonempty terminals, a terminal minimum spanning tree and
a minimum Steiner tree exist. Every terminal MST costs at most twice any tree
connecting the terminals, including an optimal Steiner tree.

The costs are nonnegative and symmetric, with zero self-cost, as recorded by
`Costs`, and satisfy the triangle inequality. Distinct vertices may have zero
cost. Nonempty terminals ensure that the library's connected trees are feasible.

Sources: E. N. Gilbert and H. O. Pollak, "Steiner Minimal Trees", SIAM Journal on
Applied Mathematics 16(1), 1968; D. P. Williamson and D. B. Shmoys,
*The Design of Approximation Algorithms*, Cambridge University Press, 2011,
Exercise 2.5(a), p. 59. -/
public theorem_wanted Costs.terminalMST_two_approximation {V : Type*} [Finite V]
    (d : Costs V) (R : Finset V) (hR : R.Nonempty)
    (htriangle : ∀ x y z, d.weight x z ≤ d.weight x y + d.weight y z) :
    (∃ T : SimpleGraph R, IsMinimumSpanningTree (d.completeEdgeWeight R) T) ∧
    (∃ (S : Finset V) (U : SimpleGraph S), d.IsMinimumSteinerTree R U) ∧
    ∀ (T : SimpleGraph R), IsMinimumSpanningTree (d.completeEdgeWeight R) T →
      ∀ (S : Finset V) (U : SimpleGraph S), R ⊆ S → U.IsTree →
        d.graphCost T ≤ 2 * d.graphCost U

end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
