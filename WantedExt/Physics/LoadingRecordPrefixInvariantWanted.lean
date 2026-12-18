/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.FluidDynamics.ToyVesselLoading

/-! # Prefix sums for the mass and vertical moment of a loaded vessel -/

namespace WantedExt.Physics

/-- Start with a hull of positive mass `M_h` at height `z_h` and a finite list of payloads
`(m, z)` with nonnegative masses. All heights are signed and use the same datum. For each `k`
from zero through the list length, the loading fold returns the hull mass plus the sum of the
first `k` masses and the hull moment `M_h * z_h` plus the sum of `m * z` over those same
entries. The accumulated mass is at least `M_h` and strictly positive, even at `k = 0`.

Source: [W. Moebs, S. J. Ling and J. Sanny, *University Physics Volume 1*
(§9.6, Eqs. (9.19) and (9.32))][moebs2016universityPhysics1] for total mass and the numerator
of the vertical center-of-mass coordinate. The source does not prove the list-fold invariant. -/
public theorem_wanted loading_record_prefix_invariant (M_h z_h : ℝ) (hHull : 0 < M_h)
    (payloads : List (ℝ × ℝ)) (hPayloads : ∀ p ∈ payloads, 0 ≤ p.1)
    (k : Fin (payloads.length + 1)) :
    let acc := (loading_record_mass_and_moment M_h z_h hHull payloads hPayloads).val.1 k
    let entries := payloads.take k.val
    acc = (M_h + (entries.map Prod.fst).sum,
      M_h * z_h + (entries.map fun p => p.1 * p.2).sum) ∧
    M_h ≤ acc.1 ∧ 0 < acc.1

end WantedExt.Physics
