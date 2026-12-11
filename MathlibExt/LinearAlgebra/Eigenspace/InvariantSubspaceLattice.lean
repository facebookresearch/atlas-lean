/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant subspaces of a diagonalizable operator

An invariant subspace is determined by its intersection with each eigenspace. Conversely, any
choice of one subspace per eigenspace gives an invariant subspace by taking their internal sum.

## Main results

* `Module.End.invtSubmoduleOrderIsoEigenspaces`: the decomposition and sum are mutually inverse
  order-preserving maps.
-/

public section

open Submodule

namespace Module.End

/-- **Invariant subspaces as a product of eigenspace subspace lattices.** Let $T$ act on a
finite-dimensional vector space over a field and suppose its eigenspaces span the space. The
lattice of $T$-invariant subspaces is order-isomorphic to the product, over its distinct
eigenvalues $\mu$, of the subspace lattices of $E_\mu$. The forward map sends $U$ to the family
of intersections $U\cap E_\mu$. The inverse takes the internal direct sum of the chosen subspaces.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§5D, Exercise 16, p. 173](https://linear.axler.net/LADR4e.pdf#page=187), for the description by
direct sums in the real or complex case. The order isomorphism over any field is derived here.

Source: S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[5.55(a), (c), p. 165](https://linear.axler.net/LADR4e.pdf#page=179), for the equivalent
hypothesis that the eigenspaces span the whole space. -/
@[expose] def invtSubmoduleOrderIsoEigenspaces {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (T : End K V) (hT : ⨆ μ : K, T.eigenspace μ = ⊤) :
    T.invtSubmodule ≃o ((μ : T.Eigenvalues) → Submodule K (T.eigenspace (μ : K))) := by
  let E (μ : T.Eigenvalues) := T.eigenspace (μ : K)
  let Parts := (μ : T.Eigenvalues) → Submodule K (E μ)
  let slice : T.invtSubmodule →o Parts :=
    ⟨fun U μ ↦ U.val.comap (E μ).subtype, fun _ _ h μ ↦ comap_mono h⟩
  let embed (A : Parts) (μ : T.Eigenvalues) := (A μ).map (E μ).subtype
  let assemble : Parts →o T.invtSubmodule := {
    toFun A := ⟨⨆ μ, embed A μ, by
      rw [mem_invtSubmodule]
      apply iSup_le
      intro μ x hx
      have he : x ∈ E μ := map_subtype_le _ _ hx
      change T x ∈ ⨆ ν, embed A ν
      rw [mem_eigenspace_iff.mp he]
      exact le_iSup (embed A) μ ((embed A μ).smul_mem _ hx)⟩
    monotone' := fun _ _ h ↦ iSup_mono fun μ ↦ map_mono (h μ) }
  apply OrderIso.ofHomInv slice assemble
  · apply OrderHom.ext
    funext A μ
    apply map_injective_of_injective (f := (E μ).subtype) Subtype.val_injective
    change (((⨆ ν, embed A ν) : Submodule K V).comap (E μ).subtype).map (E μ).subtype = embed A μ
    rw [map_comap_eq, range_subtype, inf_comm, iSup_split_single (embed A) μ,
      sup_inf_assoc_of_le _ (map_subtype_le _ _)]
    have hind : iSupIndep E := T.eigenspaces_iSupIndep.comp Subtype.val_injective
    have hrest : Disjoint (E μ) (⨆ ν, ⨆ _ : ν ≠ μ, embed A ν) :=
      (hind μ).mono_right (iSup_mono fun ν ↦ iSup_mono fun _ ↦ map_subtype_le _ _)
    rw [hrest.symm.eq_bot, sup_bot_eq]
  · apply OrderHom.ext
    funext U
    apply Subtype.ext
    change (⨆ μ, (U.val.comap (E μ).subtype).map (E μ).subtype) = U.val
    simp only [map_comap_eq, range_subtype]
    apply le_antisymm (iSup_le fun _ ↦ inf_le_right)
    have hU : U.val = ⨆ a : K, U.val ⊓ T.eigenspace a := eq_iSup_inf_genEigenspace 1 U.prop hT
    calc
      U.val = _ := hU
      _ ≤ _ := by
        apply iSup_le
        intro a
        by_cases ha : T.HasEigenvalue a
        · exact (inf_comm _ _).le.trans (le_iSup (fun μ ↦ E μ ⊓ U.val) ⟨a, ha⟩)
        · rw [not_ne_iff.mp (fun h ↦ ha (hasEigenvalue_iff.mpr h)), inf_bot_eq]
          exact bot_le

end Module.End
