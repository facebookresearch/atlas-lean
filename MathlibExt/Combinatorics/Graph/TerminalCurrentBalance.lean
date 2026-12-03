/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.ArcNetwork

/-!
# Terminal currents as nodal injections

Take six signed real terminal currents and a real charge rate as data, assuming their sum is
minus that rate. Attaching each terminal to a node of a finite arc network preserves the sum
when currents are grouped by node. Kirchhoff balance with the head-positive incidence matrix
then requires the rate to vanish. Neither the box geometry nor the derivation of the
continuity equation is part of this finite graph argument.

## References

- Jan C. Willems, *Terminals and Ports*, Proceedings of the 2010 IEEE International Symposium
  on Circuits and Systems, pp. 81–84, §§ II–III (pp. 81–82: multiterminal circuits,
  Kirchhoff's current law and terminal interconnection).
- John David Jackson, *Classical Electrodynamics*, 3rd ed., Wiley, 1999, §6.1, p. 238,
  equation (6.3) (local charge continuity, whose integrated form is the premise).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Graph.ArcNetwork

/-- **Terminal currents of a conducting box as nodal injections.** Let `V` and `E` be finite
node and arc types with decidable equality, and `tail, head : E → V` the arc endpoints. At a
fixed time take the six signed outward face fluxes `I` as given and assume their sum is
`-chargeRate`, minus the rate of change of enclosed charge (the integrated form of Jackson,
*Classical Electrodynamics*, 3rd ed., equation (6.3), p. 238). Each face is attached to one node
by `attach`, not necessarily a different node. The injection `j v` is the sum of those outward
currents attached to `v`, zero if there are none. Then `∑ v, j v = -chargeRate`, in particular
zero at steady charge. With the head-positive incidence matrix `B` (an arc contributes
`+1` at its head and `-1` at its tail), any real arc current `i` satisfying Kirchhoff balance
`B.mulVec i + j = 0` requires `chargeRate = 0`. No converse about solvability is asserted. -/
theorem terminal_current_balance {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (tail head : E → V) (attach : Fin 6 → V) (I : Fin 6 → ℝ)
    (chargeRate : ℝ) (hcont : ∑ f, I f = -chargeRate) :
    let j : V → ℝ := fun v => ∑ f with attach f = v, I f
    (∑ v, j v) = -chargeRate ∧
      ∀ i : E → ℝ, (incidenceMatrix tail head).mulVec i + j = 0 → chargeRate = 0 := by
  let j : V → ℝ := fun v => ∑ f with attach f = v, I f
  have hj : ∑ v, j v = -chargeRate := (Finset.sum_fiberwise Finset.univ attach I).trans hcont
  refine ⟨hj, fun i hKCL => ?_⟩
  have hsum := congrArg (fun x : V → ℝ => ∑ v, x v) hKCL
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_incidenceMatrix_mulVec_eq_zero,
    zero_add, Pi.zero_apply, Finset.sum_const_zero] at hsum
  exact neg_eq_zero.mp (hj.symm.trans hsum)

end MathlibExt.Combinatorics.Graph.ArcNetwork
