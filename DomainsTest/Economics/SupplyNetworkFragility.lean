/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.SupplyNetworkFragility

/-!
# Tests for supply networks with specific sourcing

* In a realization where every variety has depth `0`, every variety is functional.
* The one-tree computation gives `ρ̃(x, 0) = 1`.
* The identity satisfies Property A, and a positive constant satisfies Property C.
-/

open Set
open Domains.Economics.SupplyNetworkFragility

namespace DomainsTest.SupplyNetworkFragility

/-- A realization on one product with no inputs in which every variety has depth `0`. -/
def flat : Realization Unit where
  inputs _ := ∅
  depth _ := 0
  potential _ _ := ∅
  operational _ _ := False

/-- Every variety of `flat` is functional. -/
example : varieties Unit ⊆ flat.functional := by
  intro v hv
  simp only [Realization.functional, flat]
  exact ⟨hv, rfl⟩

/-- Depth-`0` roots are functional on every supply tree. -/
example (m n : ℕ) (x : unitInterval) : treeReliability m n x 0 = 1 :=
  treeReliability_zero m n x

/-- The identity satisfies Property A. -/
example : PropertyA id := by
  refine ⟨strictMono_id.strictMonoOn _, concaveOn_id (convex_Icc 0 1),
    ⟨fun _ => 1, continuousOn_const, ⟨1, ?_⟩, fun r _ => hasDerivWithinAt_id r _⟩, rfl⟩
  rintro _ ⟨r, -, rfl⟩
  simp

/-- A positive constant satisfies Property C. -/
example : PropertyC fun _ => 1 :=
  ⟨fun _ _ => zero_le_one, fun _ _ _ _ _ => le_rfl,
    ⟨fun _ => 0, continuousOn_const, fun _ _ => hasDerivWithinAt_const _ _ _⟩⟩

end DomainsTest.SupplyNetworkFragility
