/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.MaximalRankOneCliques
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Matrix.RankOneCliqueTests

open Module LinearMap Submodule

private abbrev F := ZMod 2
private abbrev M (d e : ℕ) := Matrix (Fin d) (Fin e) F
private abbrev L : Submodule F (Fin 2 → F) := F ∙ (Pi.single 0 1 : Fin 2 → F)
private abbrev H := ker (LinearMap.proj (R := F) (φ := fun _ : Fin 3 => F) 0)

private theorem line_dim : finrank F L = 1 := finrank_span_singleton (by simp)

private theorem quotient_dim : finrank F ((Fin 3 → F) ⧸ H) = 1 := by
  let p := LinearMap.proj (R := F) (φ := fun _ : Fin 3 => F) 0
  have h : range p = ⊤ := range_eq_top.mpr fun x => ⟨fun _ => x, rfl⟩
  exact p.quotKerEquivRange.finrank_eq.trans (by rw [h, finrank_top, finrank_self])

-- The image family at an arbitrary center has eight matrices; the kernel family has four.
example (O : M 2 3) : Set.ncard {A | range (A - O).toLin' ≤ L} = 8 ∧
    Set.ncard {A | H ≤ ker (A - O).toLin'} = 4 := by
  obtain ⟨h₁,h₂⟩ := ncard_rank_one_clique_families O
  exact ⟨(h₁ L line_dim).trans (by rw [ZMod.card]; decide),
    (h₂ H quotient_dim).trans (by rw [ZMod.card]; decide)⟩

-- These are genuinely maximal among *all* subsets, not just among affine subspaces.
example (O : M 2 3) : Maximal (fun T : Set (M 2 3) => T.Pairwise (fun A B => (A - B).rank = 1))
    {A | H ≤ ker (A - O).toLin'} :=
  (maximal_pairwise_rank_sub_one_iff (by decide) (by decide) _).mpr
    (Or.inr ⟨O, H, quotient_dim, rfl⟩)

-- The statement is not restricted to the convention that the domain is the larger space.
example (O : M 3 2) (U : Submodule F (Fin 3 → F)) (hu : finrank F U = 1) :
    Maximal (fun T : Set (M 3 2) => T.Pairwise (fun A B => (A - B).rank = 1))
      {A | range (A - O).toLin' ≤ U} :=
  (maximal_pairwise_rank_sub_one_iff (by decide) (by decide) _).mpr (Or.inl ⟨O,U,hu,rfl⟩)

end Matrix.RankOneCliqueTests
