/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.MappingTorusPresentation
import Mathlib.Tactic

noncomputable section
open MappingTorusPresentation FundamentalGroup Set Function
open scoped unitInterval
open PresentedGroup
variable {ι : Type*} (R : Set (FreeGroup ι)) (w : ι → FreeGroup ι)

-- In particular these are literal relations in the quotient, not just word labels.
example (i : ι) :
    (of (rels := relators R w) none) * of (some i) * (of none)⁻¹ =
      mk (relators R w) (FreeGroup.map some (w i)) := by
  have eq := one_of_mem (rels := relators R w) (Or.inr ⟨i, rfl⟩ :
    FreeGroup.of none * FreeGroup.of (some i) * (FreeGroup.of none)⁻¹ *
      (FreeGroup.map some (w i))⁻¹ ∈ relators R w)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv] at eq
  exact eq_of_mul_inv_eq_one eq

end
