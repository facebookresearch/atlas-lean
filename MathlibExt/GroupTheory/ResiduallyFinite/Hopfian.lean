/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Finitely generated residually finite groups are Hopfian

The proof of Mal'cev's theorem is adapted from the formalization of Puder and Parzanchevski's
*Measure Preserving Words are Primitive* (arXiv:1202.3269),
`FormalizedPapers/GroupTheory/PuderParzanchevski2014/FixedPoints/FreeGroups.lean`.
-/

private theorem finite_monoidHom_of_fg (G K : Type*) [Group G] [Group K] [Group.FG G]
    [Finite K] : Finite (G →* K) := by
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp (inferInstance : Group.FG G)
  let restrict : (G →* K) → (S → K) := fun f s ↦ f s
  apply Finite.of_injective restrict
  intro f g h
  apply MonoidHom.eq_of_eqOn_dense hS
  intro x hx
  exact congrFun h ⟨x, hx⟩

/-- Mal'cev's theorem. Every surjective endomorphism of a finitely generated residually finite
group is injective. -/
public theorem MonoidHom.injective_of_surjective_of_fg_of_residuallyFinite
    {G : Type*} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (f : G →* G) (hf : Function.Surjective f) : Function.Injective f := by
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply (Subgroup.eq_bot_iff_forall f.ker).mpr
  intro g hg
  by_contra hne
  obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hne
  let q := QuotientGroup.mk' H.toSubgroup
  have : Finite (G →* G ⧸ H.toSubgroup) := finite_monoidHom_of_fg G _
  let precomp : (G →* G ⧸ H.toSubgroup) → (G →* G ⧸ H.toSubgroup) := fun r ↦ r.comp f
  have hinj : Function.Injective precomp := by
    intro r s h
    ext x
    obtain ⟨y, rfl⟩ := hf x
    exact DFunLike.congr_fun h y
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hinj q
  apply hH
  apply (QuotientGroup.eq_one_iff g).mp
  change q g = 1
  rw [← hr]
  change r (f g) = 1
  rw [show f g = 1 from hg, map_one]
