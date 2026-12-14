/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackAction

open GroupKnapsack

variable {G : Type*} [Group G]

-- In the left regular action, the identity has trivial stabilizer.
example {n : ℕ} (bases : Fin n → G) (target : G) :
    IntActionReachable bases (1 : G) (target • (1 : G)) ↔ IntSolvable bases target :=
  intActionReachable_target_iff bases target 1 (by
    intro a ha
    simpa only [smul_eq_mul, mul_one] using ha)

@[instance_reducible] private def trivialAction : MulAction G Unit where
  smul _ _ := ()
  one_smul _ := Subsingleton.elim _ _
  mul_smul _ _ _ := rfl

-- Under a trivial action the empty product reaches the target point for every target,
-- but the empty knapsack has no solution when the group target is not the identity.
example (target : G) (h : target ≠ 1) :
    letI := trivialAction (G := G)
    NatActionReachable (Fin.elim0 : Fin 0 → G) () (target • ()) ∧
      ¬ NatSolvable (Fin.elim0 : Fin 0 → G) target := by
  let _ : MulAction G Unit := trivialAction
  refine ⟨⟨Fin.elim0, rfl⟩, ?_⟩
  rintro ⟨x, hx⟩
  apply h
  simpa only [List.ofFn_zero, List.prod_nil] using hx.symm
