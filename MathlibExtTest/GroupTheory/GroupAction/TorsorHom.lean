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

#check @MulAction.nonempty_equiv_iff_torsorHom_eq
#check @MulAction.free_of_torsor
#check @MulAction.isPretransitive_of_torsor
#check @MulAction.torsorHom
#check @MulAction.smul_eq_torsorHom_smul
#check @MulAction.torsorHom_unique
#check @MulAction.continuous_torsorHom
#check @MulAction.torsorHom_torsorOfHom

/-- The homomorphism attached to `M` with `G` acting through `ρ` is `ρ`; so two homomorphisms
give isomorphic principal homogeneous sets exactly when they are equal. -/
example {G M : Type} [Group G] [CommGroup M] (ρ σ : G →* M) :
    (∃ e : TorsorOfHom ρ ≃ TorsorOfHom σ, (∀ (g : G) x, e (g • x) = g • e x) ∧
        ∀ (m : M) x, e (m • x) = m • e x) ↔ ρ = σ := by
  rw [nonempty_equiv_iff_torsorHom_eq (TorsorOfHom.free ρ) (TorsorOfHom.free σ),
    torsorHom_torsorOfHom, torsorHom_torsorOfHom]

/-- For a continuous action on a discrete set, the attached homomorphism is continuous. -/
example {G M X : Type} [Group G] [CommGroup M] [MulAction G X] [MulAction M X]
    [SMulCommClass G M X] [IsPretransitive M X] [Nonempty X] [TopologicalSpace G]
    [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [TopologicalSpace M]
    (hfree : ∀ (m : M) (x : X), m • x = x → m = 1) :
    Continuous (torsorHom (G := G) hfree) :=
  continuous_torsorHom hfree
