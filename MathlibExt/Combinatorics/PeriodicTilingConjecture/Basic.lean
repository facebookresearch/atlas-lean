/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Reductions.Tiling

/-!
# Systems of tiling equations

A system of tiling equations `A ⊕ F i = G` (one unknown tiling set `A` for every tile `F i`) and
its aperiodicity, after Section 3 of R. Greenfeld and T. Tao, *A counterexample to the periodic
tiling conjecture*, Ann. of Math. 200 (2024). We also record that aperiodicity of a single tiling
equation is invariant under isomorphisms of the ambient group.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

/-- **Aperiodic system of tiling equations.** A family of sets `F i` in an abelian group `G`
forms an aperiodic system of tiling equations if some `A ⊆ G` tiles `G` with every `F i`
simultaneously, and no such common tiling set is periodic. -/
structure IsAperiodicTilingSystem {ι : Type*} (F : ι → Set G) : Prop where
  solvable : ∃ A, ∀ i, IsTiling (F i) A
  aperiodic : ∀ A, (∀ i, IsTiling (F i) A) → ¬ IsPeriodicTilingSet A

/-- Aperiodicity of a tiling equation is preserved by an isomorphism of the ambient groups. -/
theorem IsAperiodicTilingEquation.image_addEquiv {G' : Type*} [AddCommGroup G'] (e : G ≃+ G')
    {F : Set G} (h : IsAperiodicTilingEquation F) : IsAperiodicTilingEquation (e '' F) := by
  obtain ⟨⟨A, hA⟩, hap⟩ := h
  refine ⟨⟨e '' A, Reductions.IsTiling.image_addEquiv e hA⟩, fun A' hA' hper => ?_⟩
  have hA'' : IsTiling F (e.symm '' A') := by
    have := Reductions.IsTiling.image_addEquiv e.symm hA'
    rwa [← Set.image_comp, show (e.symm ∘ e : G → G) = id from funext e.symm_apply_apply,
      Set.image_id] at this
  exact hap _ hA'' (Reductions.IsPeriodicTilingSet.image_of_surjective
    e.symm.toAddMonoidHom e.symm.surjective hper)

end MathlibExt.Combinatorics.PeriodicTiling
