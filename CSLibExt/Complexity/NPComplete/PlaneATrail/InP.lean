/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlaneATrail.DeciderPoly
import CSLibExt.Complexity.NPComplete.PlaneATrail.DeciderCorrect

/-!
# Minimum-cost A-trails of four-regular plane graphs in polynomial time

This module proves `planeATrailTurningCostDec_mem_P`: deciding whether a connected four-regular
plane multigraph with turning costs has an A-trail (an Eulerian circuit whose consecutive edges
are consecutive in the rotation at their common vertex) of turning cost at most a given bound is
in P.

## Implementation notes

The proof follows the source's reduction to a minimum spanning tree.

* `PlaneATrail/Circuits.lean` and `MathlibExt/Combinatorics/FourRegularMap/` reduce A-trails to
  states of the vertices (a choice, at each vertex, of the pair of transitions within the white
  or the black corners of a face 2-colouring), and the state's transition system to the
  permutation `ρ` of the darts whose orbits are its closed trails; a state gives an A-trail
  exactly when `ρ` has two orbits, which happens exactly when the vertices taking the in-state
  form a spanning tree of the Tait graph on the black corner cycles
  (`Map.Colouring.cycleQuotientCount_ρ_eq_two_iff_isSpanningTree`).
* `PlaneATrail/Optimum.lean` writes the turning cost of a state as the sum of the out-costs plus
  the weights `costIn - costOut` of the in-vertices, and proves with the matroid exchange
  argument of `MathlibExt/Combinatorics/SetoidSpanningTree.lean` that Kruskal's tree, taken in
  increasing order of weight, has least weight among spanning trees (`isYes_iff`).
* `PlaneATrail/Decider.lean` is an explicit decision procedure over the encoded instance:
  structural checks, a face 2-colouring and connectivity through relaxation closures, Kruskal's
  algorithm with the forest test as a closure, and exact rational arithmetic on numerator and
  denominator pairs. `PlaneATrail/DeciderCorrect.lean` proves it agrees with `IsYes`
  (`decider_eq`).
* `PlaneATrail/DeciderPoly.lean` realizes every step of the decision procedure by a
  polynomial-time function of bit strings (`pDecider`), and
  `CSLibExt/Computability/Complexity/PolynomialEncoding/Canon.lean` re-encodes decodable inputs
  canonically in polynomial time (`isPolyTime_of_canonPoly`).

## References

* J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the complexity
  of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3 (Section 5), whose
  proof reduces minimum-cost A-trails of four-regular plane graphs to minimum spanning trees of
  the Tait graph. The face 2-colouring, the state model, the orbit count and the exchange
  argument are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

open Cslib.Complexity.PolynomialEncoding PlaneTurningCostInstance

/-- **Minimum-cost A-trails of four-regular plane graphs in polynomial time.** The decision
problem `planeATrailTurningCostDec`, asking whether a four-regular plane multigraph with turning
costs has an Eulerian circuit without crossing transitions of turning cost at most a given bound,
belongs to P.

Source: J. A. Ellis-Monaghan, A. McDowell, I. Moffatt and G. Pangborn, *DNA origami and the
complexity of Eulerian circuits with turning costs*, arXiv:1309.4662 (2013), Theorem 3
(Section 5). -/
theorem planeATrailTurningCostDec_mem_P :
    planeATrailTurningCostDec ∈ Cslib.Complexity.P := by
  classical
  have hT : CanonPoly PlaneTurningCostInstance :=
    canonPoly_prod
      (canonPoly_prod canonPoly_nat
        (canonPoly_prod (canonPoly_list (canonPoly_prod canonPoly_nat canonPoly_nat))
          (canonPoly_prod
            (canonPoly_list (canonPoly_prod canonPoly_nat (canonPoly_prod canonPoly_nat
              (canonPoly_prod canonPoly_nat (canonPoly_prod canonPoly_nat canonPoly_nat)))))
            (canonPoly_prod canonPoly_nat canonPoly_nat))))
      (canonPoly_list (canonPoly_list canonPoly_nat))
  have hD : PolyFun (fun i : PlaneTurningCostInstance => decide i.IsYes) :=
    pDecider.congr fun i => decider_eq (i := i)
  change MetaMathlibExt.ComplexityTheory.IsPolyTime planeATrailTurningCostDec
  convert isPolyTime_of_canonPoly hT hD using 1
  funext x
  unfold planeATrailTurningCostDec
  split
  · next i h => rw [h]
  · next h => rw [h]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
