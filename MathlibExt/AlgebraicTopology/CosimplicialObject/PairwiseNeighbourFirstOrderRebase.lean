/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourFirstOrderExtension

/-!
# Rebasing first-order pairwise-neighbour coordinates

Under the square-zero extension comparison, a simplex map acts as the identity on scalars
and as the linear map that sends a vertex vector to the vector of its image minus that of
the image of vertex zero. The vector of vertex zero is zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v)

/-- The displacement vector of vertex zero is zero; that of vertex `b.succ` in direction `i`
is the unit basis vector at `(b, i)`. -/
def displacementVector (K : SimplexCategory) (v : Fin (K.len + 1)) (i : ι) :
    (Fin K.len × ι) →₀ R :=
  Fin.cases 0 (fun b ↦ Finsupp.single (b, i) 1) v

@[simp] theorem displacementVector_zero (K : SimplexCategory) (i : ι) :
    displacementVector R ι K 0 i = 0 := rfl

@[simp] theorem displacementVector_succ (K : SimplexCategory) (b : Fin K.len) (i : ι) :
    displacementVector R ι K b.succ i = Finsupp.single (b, i) 1 := rfl

/-- For `θ : K ⟶ L`, the linear map on displacements sends the unit vector of `(b, i)`
to the vector of `θ(b.succ)` minus that of `θ(0)`, in direction `i`. -/
def rebaseLinear {K L : SimplexCategory} (θ : K ⟶ L) :
    ((Fin K.len × ι) →₀ R) →ₗ[R] ((Fin L.len × ι) →₀ R) :=
  Finsupp.linearCombination R (fun bi ↦
    displacementVector R ι L (θ.toOrderHom bi.1.succ) bi.2 -
      displacementVector R ι L (θ.toOrderHom 0) bi.2)

/-- Rebasing any vertex vector gives its image vector minus the image of the base vector. -/
@[simp]
theorem rebaseLinear_displacementVector {K L : SimplexCategory} (θ : K ⟶ L)
    (v : Fin (K.len + 1)) (i : ι) :
    rebaseLinear R ι θ (displacementVector R ι K v i) =
      displacementVector R ι L (θ.toOrderHom v) i -
        displacementVector R ι L (θ.toOrderHom 0) i := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨b, rfl⟩
  · simp
  · simp [rebaseLinear]

/-- Linear rebasing along the identity is the identity on displacements. -/
@[simp]
theorem rebaseLinear_id (K : SimplexCategory) :
    rebaseLinear R ι (𝟙 K) = LinearMap.id := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ r
  simp [rebaseLinear, Finsupp.smul_single]

/-- Linear rebasing follows the covariant composition of simplex maps. -/
theorem rebaseLinear_comp {K L M : SimplexCategory} (θ : K ⟶ L) (φ : L ⟶ M) :
    rebaseLinear R ι (θ ≫ φ) = (rebaseLinear R ι φ).comp (rebaseLinear R ι θ) := by
  apply Finsupp.lhom_ext
  rintro ⟨b, i⟩ r
  have hb (J : SimplexCategory) (a : Fin J.len × ι) :
      Finsupp.single a r = r • (Finsupp.single a 1 : (Fin J.len × ι) →₀ R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hb K, map_smul, map_smul]
  congr 1
  change rebaseLinear R ι (θ ≫ φ) (displacementVector R ι K b.succ i) =
    rebaseLinear R ι φ (rebaseLinear R ι θ (displacementVector R ι K b.succ i))
  simp only [rebaseLinear_displacementVector, map_sub, SimplexCategory.comp_toOrderHom,
    OrderHom.comp_coe, Function.comp_apply, sub_sub_sub_cancel_right]

/-- The order-one comparison sends a projected vertex coordinate to its displacement vector
in the square-zero summand. -/
@[simp]
theorem firstOrderToSquareZero_vertex (K : SimplexCategory) (v : Fin (K.len + 1)) (i : ι) :
    firstOrderToSquareZero R ι K (truncation R ι 1 K (vertex R v i)) =
      TrivSqZeroExt.inr (displacementVector R ι K v i) := by
  rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨b, rfl⟩
  · rw [vertex_zero, map_zero, map_zero, displacementVector_zero, TrivSqZeroExt.inr_zero]
  · exact firstOrderToSquareZero_coord R ι K b i

/-- Under the order-one equivalences, the actual truncated rebase is the native square-zero
extension map of `rebaseLinear`, with the scalar summand unchanged. -/
theorem firstOrderSquareZeroEquiv_comp_reindex {K L : SimplexCategory} (θ : K ⟶ L) :
    (firstOrderSquareZeroEquiv R ι L).toAlgHom.comp (truncatedReindex R 1 θ) =
      (TrivSqZeroExt.map (rebaseLinear R ι θ)).comp (firstOrderSquareZeroEquiv R ι K).toAlgHom := by
  apply Ideal.Quotient.algHom_ext
  apply algHom_ext R
  intro b i
  change firstOrderToSquareZero R ι L
      (truncatedReindex R 1 θ (truncation R ι 1 K (coord R b i))) =
    TrivSqZeroExt.map (rebaseLinear R ι θ)
      (firstOrderToSquareZero R ι K (truncation R ι 1 K (coord R b i)))
  rw [truncatedReindex_coord, map_sub, firstOrderToSquareZero_vertex,
    firstOrderToSquareZero_vertex, firstOrderToSquareZero_coord, TrivSqZeroExt.map_inr]
  rw [← TrivSqZeroExt.inr_sub]
  exact congrArg TrivSqZeroExt.inr (rebaseLinear_displacementVector R ι θ b.succ i).symm

/-- The scalar component of an order-one coordinate-ring element is unchanged by reindexing. -/
@[simp]
theorem firstOrderSquareZeroEquiv_reindex_fst {K L : SimplexCategory} (θ : K ⟶ L)
    (q : TruncatedCoordinateRing R ι 1 K) :
    (firstOrderSquareZeroEquiv R ι L (truncatedReindex R 1 θ q)).fst =
      (firstOrderSquareZeroEquiv R ι K q).fst := by
  have h := AlgHom.congr_fun (firstOrderSquareZeroEquiv_comp_reindex R ι θ) q
  exact (congrArg TrivSqZeroExt.fst h).trans (TrivSqZeroExt.fst_map _ _)

/-- The displacement coordinate of the truncated rebase is the linear rebase of the original
displacement. -/
@[simp]
theorem firstOrderSquareZeroEquiv_reindex_snd {K L : SimplexCategory} (θ : K ⟶ L)
    (q : TruncatedCoordinateRing R ι 1 K) :
    (firstOrderSquareZeroEquiv R ι L (truncatedReindex R 1 θ q)).snd =
      rebaseLinear R ι θ (firstOrderSquareZeroEquiv R ι K q).snd := by
  have h := AlgHom.congr_fun (firstOrderSquareZeroEquiv_comp_reindex R ι θ) q
  exact (congrArg TrivSqZeroExt.snd h).trans (TrivSqZeroExt.snd_map _ _)

end PairwiseNeighbour
