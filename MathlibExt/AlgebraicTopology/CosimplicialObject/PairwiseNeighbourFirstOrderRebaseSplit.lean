/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase

/-!
# Split maps on first-order pairwise-neighbour coordinates

An injective simplex map retracts by sending a vertex to the greatest source vertex
whose image is at most it, with vertex zero as the default. A surjective simplex map
has a monotone section. These splittings act by the corresponding linear rebase and
by the actual order-one quotient rebase in the same covariant direction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable {K L : SimplexCategory}

/-- The retraction of an injective simplex map sends a vertex to the greatest index whose
image is at most that vertex, or to zero if there is no such index. -/
def rebaseSplitMonoOfInjective (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    SplitMono θ where
  retraction := SimplexCategory.Hom.mk
    ⟨fun j ↦ (Finset.univ.filter (fun i ↦ θ.toOrderHom i ≤ j)).sup id,
      fun _ _ hj ↦ Finset.sup_mono fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans hj⟩⟩
  id := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    change (Finset.univ.filter (fun j ↦ θ.toOrderHom j ≤ θ.toOrderHom i)).sup id = i
    have hstrict := θ.toOrderHom.monotone.strictMono_of_injective hθ
    apply le_antisymm
    · exact Finset.sup_le fun j hj ↦ hstrict.le_iff_le.mp (Finset.mem_filter.mp hj).2
    · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

/-- A surjective simplex map with its section from the split epimorphisms of the simplex
category. The section picks a vertex in each fiber and is monotone. -/
def rebaseSplitEpiOfSurjective (θ : K ⟶ L) (hθ : Function.Surjective θ.toOrderHom) :
    SplitEpi θ := by
  letI : Epi θ := SimplexCategory.epi_iff_surjective.mpr hθ
  letI : IsSplitEpi θ := isSplitEpi_of_epi θ
  exact ⟨section_ θ, IsSplitEpi.id θ⟩

variable (R : Type u) [CommRing R] (ι : Type v)

/-- For a section followed by its retraction, the corresponding linear displacement maps
compose to the identity. -/
theorem rebaseLinear_split {θ : K ⟶ L} {ρ : L ⟶ K} (h : θ ≫ ρ = 𝟙 K) :
    (rebaseLinear R ι ρ).comp (rebaseLinear R ι θ) = LinearMap.id := by
  rw [← rebaseLinear_comp, h, rebaseLinear_id]

/-- The native square-zero extension maps induced by a section and its retraction compose
to the identity of the extension algebra. -/
theorem squareZeroMap_rebaseLinear_split {θ : K ⟶ L} {ρ : L ⟶ K} (h : θ ≫ ρ = 𝟙 K) :
    (TrivSqZeroExt.map (rebaseLinear R ι ρ)).comp (TrivSqZeroExt.map (rebaseLinear R ι θ)) =
      AlgHom.id R _ := by
  rw [← TrivSqZeroExt.map_comp_map, rebaseLinear_split R ι h, TrivSqZeroExt.map_id]

/-- The order-one quotient maps induced by a section and its retraction compose to the
identity of the original quotient algebra. -/
theorem firstOrderReindex_split {θ : K ⟶ L} {ρ : L ⟶ K} (h : θ ≫ ρ = 𝟙 K) :
    (truncatedReindex (ι := ι) R 1 ρ).comp (truncatedReindex R 1 θ) = AlgHom.id R _ := by
  rw [← truncatedReindex_comp, h, truncatedReindex_id]

end PairwiseNeighbour
