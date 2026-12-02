/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AutomorphismOrbits

/-! # Regression checks for Kourovka Notebook Problem 3.7 -/

open MathlibExt.GroupTheory.AutomorphismOrbits
open MathlibExt.GroupTheory.EAutomorphismAlgebraicKourovka3Problem7Wanted

-- On the infinite cyclic group, the identity has trivial displacement.
example : IsEAutomorphism (1 : MulAut (Multiplicative ℤ)) := by
  apply isEAutomorphism_iff_not_le.mpr
  classical
  intro A B _ _ hBA
  have hx : ∃ x ∈ B, x ∉ A := by
    by_contra! h
    exact hBA (fun x hx ↦ h x hx)
  obtain ⟨x, hxB, hxA⟩ := hx
  exact ⟨x, hxB, hxA, by simpa only [MulAut.one_apply, inv_mul_cancel] using A.one_mem⟩

-- Independently, each forward orbit of the identity generates exactly the powers of its seed.
example : IsAlgebraicAutomorphism (1 : MulAut (Multiplicative ℤ)) := by
  apply isAlgebraicAutomorphism_iff_exists_fg.mpr
  intro g
  let K := Subgroup.zpowers g
  refine ⟨K, (Subgroup.fg_iff _).mpr ⟨{g}, (Subgroup.zpowers_eq_closure g).symm,
    Set.finite_singleton g⟩, ?_, Subgroup.mem_zpowers g, Subgroup.zpowers_le.mpr ?_⟩
  · intro x hx
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.one_apply] using hx
  · exact Subgroup.subset_closure ⟨0, by simp⟩

example : eAutomorphismIsAlgebraic := eAutomorphismIsAlgebraic_holds
