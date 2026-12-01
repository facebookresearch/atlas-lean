/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupAction.TorsorHom

/-!
# Principal homogeneous sets with a commuting action: API checks
-/

open MulAction

#check @MulAction.exists_equivariant_equiv_iff_commutingHom_eq
#check @MulAction.isCancelSMul_of_torsor
#check @MulAction.isPretransitive_of_torsor
#check @MulAction.bijective_smul_of_isCancelSMul
#check @MulAction.continuous_commutingHom
#check @MulAction.commutingHom_torsorOfHom

/-- The homomorphism attached to `M` with `G` acting through `ρ` is `ρ`; so two homomorphisms
give isomorphic principal homogeneous sets exactly when they are equal. -/
example {G M : Type} [Group G] [CommGroup M] (ρ σ : G →* M) :
    (∃ e : TorsorOfHom ρ ≃ TorsorOfHom σ, (∀ (g : G) x, e (g • x) = g • e x) ∧
        ∀ (m : M) x, e (m • x) = m • e x) ↔ ρ = σ := by
  rw [exists_equivariant_equiv_iff_commutingHom_eq, commutingHom_torsorOfHom,
    commutingHom_torsorOfHom]

/-- For a continuous action on a discrete set, the attached homomorphism is continuous. -/
example {G M X : Type} [Group G] [CommGroup M] [MulAction G X] [MulAction M X]
    [SMulCommClass G M X] [IsPretransitive M X] [IsCancelSMul M X] [Nonempty X]
    [TopologicalSpace G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    [TopologicalSpace M] :
    Continuous (commutingHom G M X) :=
  continuous_commutingHom
