/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.InvariantSesqForm
import Mathlib.Tactic

namespace MathlibExtTest.RepresentationTheory.InvariantSesqForm

open Representation

-- Every finite-dimensional complex representation of a finite group has an anisotropic
-- invariant form for which the averages over all subgroups are self-adjoint.
example {G V : Type} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, (∀ x, B x x = 0 → x = 0) ∧
      ∀ (S : Subgroup G) [Fintype S],
        haveI : Invertible (Fintype.card S : ℂ) := invertibleOfNonzero (by simp)
        LinearMap.IsAdjointPair B B (averageMap (ρ.comp S.subtype))
          (averageMap (ρ.comp S.subtype)) := by
  obtain ⟨B, hB, hinv⟩ := exists_invariant_sesqForm ρ
  exact ⟨B, hB, fun S _ => isAdjointPair_averageMap_comp_subtype ρ S B hinv⟩

-- The invariant form is anisotropic: a nonzero vector has nonzero length.
example {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (v : V) (hv : v ≠ 0) :
    ∃ B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, B v v ≠ 0 ∧ ∀ g x y, B (ρ g x) (ρ g y) = B x y := by
  obtain ⟨B, hB, hinv⟩ := exists_invariant_sesqForm ρ
  exact ⟨B, fun h => hv (hB v h), hinv⟩

end MathlibExtTest.RepresentationTheory.InvariantSesqForm
