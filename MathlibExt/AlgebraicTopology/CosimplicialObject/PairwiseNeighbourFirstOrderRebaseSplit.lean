/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderRebase

/-!
# The greatest-preimage retraction on first-order coordinates

For an injective simplex map, retract a vertex to the greatest source vertex whose image
is at most that vertex, using zero below the image. This choice fixes vertex zero, even
when the original map does not, so its rebase sends each displacement to a single vertex
vector without a basepoint correction.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable {K L : SimplexCategory}

/-- The monotone map sending each target vertex to the supremum of the source vertices whose
image is at most it. The supremum of the empty set is vertex zero. -/
def greatestPreimageRetraction (θ : K ⟶ L) : L ⟶ K :=
  SimplexCategory.Hom.mk
    ⟨fun j ↦ (Finset.univ.filter (fun i ↦ θ.toOrderHom i ≤ j)).sup id,
      fun _ _ hj ↦ Finset.sup_mono fun _ hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans hj⟩⟩

/-- The vertex map of the selected retraction is the finite supremum of the lower preimages. -/
theorem greatestPreimageRetraction_apply (θ : K ⟶ L) (j : Fin (L.len + 1)) :
    (greatestPreimageRetraction θ).toOrderHom j =
      (Finset.univ.filter (fun i ↦ θ.toOrderHom i ≤ j)).sup id := rfl

/-- A vertex strictly below the first image vertex retracts to zero. -/
theorem greatestPreimageRetraction_of_lt (θ : K ⟶ L) {j : Fin (L.len + 1)}
    (hj : j < θ.toOrderHom 0) : (greatestPreimageRetraction θ).toOrderHom j = 0 := by
  have hempty : (Finset.univ.filter (fun i ↦ θ.toOrderHom i ≤ j)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact hj.not_ge ((θ.toOrderHom.monotone (Fin.zero_le i)).trans hi)
  rw [greatestPreimageRetraction_apply, hempty, Finset.sup_empty]
  rfl

/-- The selected retraction takes every image vertex of an injection to its preimage. -/
@[simp]
theorem greatestPreimageRetraction_image (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom)
    (i : Fin (K.len + 1)) : (greatestPreimageRetraction θ).toOrderHom (θ.toOrderHom i) = i := by
  rw [greatestPreimageRetraction_apply]
  have hstrict := θ.toOrderHom.monotone.strictMono_of_injective hθ
  apply le_antisymm
  · exact Finset.sup_le fun j hj ↦ hstrict.le_iff_le.mp (Finset.mem_filter.mp hj).2
  · exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)

/-- The selected retraction sends zero to zero, even if the injection does not preserve zero. -/
@[simp]
theorem greatestPreimageRetraction_zero (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    (greatestPreimageRetraction θ).toOrderHom 0 = 0 := by
  rcases (Fin.zero_le (θ.toOrderHom 0)).eq_or_lt with he | hl
  · rw [he, greatestPreimageRetraction_image θ hθ]
  · exact greatestPreimageRetraction_of_lt θ hl

/-- An injection followed by its greatest-preimage retraction is the identity simplex map. -/
theorem comp_greatestPreimageRetraction (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    θ ≫ greatestPreimageRetraction θ = 𝟙 K := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  exact greatestPreimageRetraction_image θ hθ i

variable (R : Type u) [CommRing R] (ι : Type v)

/-- In the linear retraction, a generator with coefficient `a` becomes `a` times the vertex
vector at its greatest lower preimage. This is zero if that vertex is zero. -/
theorem rebaseLinear_greatestPreimageRetraction_single
    (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) (b : Fin L.len) (i : ι) (a : R) :
    rebaseLinear R ι (greatestPreimageRetraction θ) (Finsupp.single (b, i) a) =
      a • displacementVector R ι K ((greatestPreimageRetraction θ).toOrderHom b.succ) i := by
  rw [rebaseLinear, Finsupp.linearCombination_single]
  rw [greatestPreimageRetraction_zero θ hθ, displacementVector_zero, sub_zero]

/-- The retraction on the order-one quotient sends a block coordinate to the projected
vertex coordinate at the greatest lower preimage, without subtracting a basepoint term. -/
theorem truncatedReindex_greatestPreimageRetraction_coord
    (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) (b : Fin L.len) (i : ι) :
    truncatedReindex R 1 (greatestPreimageRetraction θ) (truncation R ι 1 L (coord R b i)) =
      truncation R ι 1 K (vertex R ((greatestPreimageRetraction θ).toOrderHom b.succ) i) := by
  rw [truncatedReindex_coord, greatestPreimageRetraction_zero θ hθ, vertex_zero, map_zero, sub_zero]

/-- Rebasing along the selected retraction is a left inverse to the injection on
free displacement modules. -/
theorem rebaseLinear_greatestPreimageRetraction_comp
    (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    (rebaseLinear R ι (greatestPreimageRetraction θ)).comp (rebaseLinear R ι θ) = LinearMap.id := by
  rw [← rebaseLinear_comp, comp_greatestPreimageRetraction θ hθ, rebaseLinear_id]

/-- The actual order-one rebase along the selected retraction is a left inverse on the
coordinate quotients. -/
theorem truncatedReindex_greatestPreimageRetraction_comp
    (θ : K ⟶ L) (hθ : Function.Injective θ.toOrderHom) :
    (truncatedReindex (ι := ι) R 1 (greatestPreimageRetraction θ)).comp (truncatedReindex R 1 θ) =
      AlgHom.id R _ := by
  rw [← truncatedReindex_comp, comp_greatestPreimageRetraction θ hθ, truncatedReindex_id]

end PairwiseNeighbour
