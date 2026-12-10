/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.ConeContractible

/-!
# Tests of the contraction of the quotient cone
-/

open MetaMathlibExt MetaMathlibExt.TopologicalCone
open scoped unitInterval

namespace MathlibExtTest.ConeContractible

-- A nonempty disconnected base is allowed.
example : ContractibleSpace (TopologicalCone Bool) := contractibleSpace Bool

-- The endpoint is the same vertex even when its representative uses a different base point.
example {X : Type*} [TopologicalSpace X] (a b : X) (s : I) :
    contractingHomotopy a (1, Quotient.mk (topologicalConeSetoid X) (b, s)) =
      Quotient.mk (topologicalConeSetoid X) (b, 0) := by
  simp only [contractingHomotopy_mk, unitInterval.symm_one, zero_mul]

-- Distinct base points remain distinct at positive height, even after half the contraction.
example (t : I) (ht : (t : ℝ) < 1) :
    contractingHomotopy false (t, Quotient.mk (topologicalConeSetoid Bool) (true, 1)) ≠
      contractingHomotopy false (t, Quotient.mk (topologicalConeSetoid Bool) (false, 1)) := by
  simp only [contractingHomotopy_mk, mul_one]
  intro h
  rcases Quotient.exact h with h | ⟨h, _⟩
  · exact Bool.noConfusion (congrArg Prod.fst h)
  · change 1 - (t : ℝ) = 0 at h
    linarith

-- Without a point in the base the quotient has no vertex, so it is not contractible.
example : ¬ ContractibleSpace (TopologicalCone Empty) := by
  intro hc
  obtain ⟨e⟩ := hc.hequiv_unit'
  obtain ⟨⟨a, _⟩, _⟩ := Quotient.exists_rep (e.invFun ())
  exact a.elim

end MathlibExtTest.ConeContractible
