/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centralizers of abelian transitive permutation groups

An abelian group `G` of permutations of `α` acting transitively is self-centralizing in
`Equiv.Perm α`: every permutation commuting with all of `G` already lies in `G`.

If `σ` commutes with `G`, choose `x` and `h ∈ G` with `h x = σ x`; for `y = g x` we get
`σ y = g (σ x) = g (h x) = h (g x) = h y`, so `σ = h`.

## Main results

* `Subgroup.mem_of_mem_centralizer_of_isPretransitive`: the self-centralizing property.
-/

@[expose] public section

namespace Subgroup

/-- An abelian subgroup `G` of `Equiv.Perm α` acting transitively on a nonempty type `α` contains
every permutation that commutes with all of its elements. -/
theorem mem_of_mem_centralizer_of_isPretransitive {α : Type*} [Nonempty α]
    (G : Subgroup (Equiv.Perm α)) (hAbelian : ∀ g h : G, g * h = h * g)
    [MulAction.IsPretransitive G α] {σ : Equiv.Perm α}
    (hσ : σ ∈ Subgroup.centralizer (G : Set (Equiv.Perm α))) : σ ∈ G := by
  have hTransitive : ∀ x y : α, ∃ g : G, (g : Equiv.Perm α) x = y := fun x y =>
    MulAction.exists_smul_eq G x y
  have hComm : ∀ g : G, σ * (g : Equiv.Perm α) = (g : Equiv.Perm α) * σ := fun g =>
    (Subgroup.mem_centralizer_iff.mp hσ g g.2).symm
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨h, hh⟩ := hTransitive x₀ (σ x₀)
  suffices (h : Equiv.Perm α) = σ by exact this ▸ h.2
  refine Equiv.Perm.ext fun y => ?_
  obtain ⟨g, hg⟩ := hTransitive x₀ y
  rw [← hg]
  have comm_σg : σ ((↑g : Equiv.Perm α) x₀) = (↑g : Equiv.Perm α) (σ x₀) := by
    have h2 : (σ * (↑g : Equiv.Perm α)) x₀ = ((↑g : Equiv.Perm α) * σ) x₀ :=
      congrFun (congrArg DFunLike.coe (hComm g)) x₀
    simpa only [Equiv.Perm.mul_apply] using h2
  have comm_hg : (↑h : Equiv.Perm α) ((↑g : Equiv.Perm α) x₀) =
      (↑g : Equiv.Perm α) ((↑h : Equiv.Perm α) x₀) := by
    have hab_val : (↑(g * h) : Equiv.Perm α) = (↑(h * g) : Equiv.Perm α) :=
      congrArg Subtype.val (hAbelian g h)
    have h1 : ((↑g : Equiv.Perm α) * (↑h : Equiv.Perm α)) x₀ =
        ((↑h : Equiv.Perm α) * (↑g : Equiv.Perm α)) x₀ := by
      change ((↑(g * h) : Equiv.Perm α)) x₀ = ((↑(h * g) : Equiv.Perm α)) x₀
      rw [hab_val]
    simpa only [Equiv.Perm.mul_apply] using h1.symm
  rw [comm_hg, hh]
  exact comm_σg.symm

end Subgroup
