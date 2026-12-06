/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourCoordinates
public import MathlibExt.RingTheory.MvPolynomial.PairwiseNeighbourAugmentation

/-!
# Augmentation truncations of based pairwise-neighbour coordinates

Rebasing commutes with evaluation at the zero tuple. Hence each covariant coordinate
substitution preserves every power of the augmentation kernel. Quotienting by the
`(order + 1)`st power in each simplex degree gives a cosimplicial algebra at fixed order,
and the quotient maps form a natural transformation from the untruncated coordinates.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] {ι : Type v}

/-- Evaluation at the zero tuple sends each vertex coordinate to zero. -/
@[simp]
theorem augmentation_vertex {k : ℕ} (w : Fin (k + 1)) (i : ι) :
    augmentation R k ι (vertex R w i) = 0 := by
  rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨b, rfl⟩ <;> simp

/-- Evaluation at the zero tuple commutes with the coordinate substitution for `θ`. -/
@[simp]
theorem augmentation_comp_reindex {K L : SimplexCategory} (θ : K ⟶ L) :
    (augmentation R L.len ι).comp (reindex R θ) = augmentation R K.len ι := by
  apply algHom_ext R
  intro b i
  simp [reindex_coord]

/-- Reindexing maps the `n`th power of the source augmentation kernel into the `n`th power
of the target kernel. -/
theorem map_ker_augmentation_pow_le {K L : SimplexCategory} (θ : K ⟶ L) (n : ℕ) :
    Ideal.map (reindex (ι := ι) R θ).toRingHom
        (RingHom.ker (augmentation R K.len ι).toRingHom ^ n) ≤
      RingHom.ker (augmentation R L.len ι).toRingHom ^ n := by
  have h : Ideal.map (reindex (ι := ι) R θ).toRingHom
      (RingHom.ker (augmentation R K.len ι).toRingHom) ≤
      RingHom.ker (augmentation R L.len ι).toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change augmentation R L.len ι (reindex R θ x) = 0
    exact (AlgHom.congr_fun (augmentation_comp_reindex R θ) x).trans (RingHom.mem_ker.mp hx)
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono h n

variable (ι) in
/-- The order-`order` truncation of the coordinates in degree `K` is the quotient by the
`(order + 1)`st power of the augmentation kernel. -/
abbrev TruncatedCoordinateRing (order : ℕ) (K : SimplexCategory) :=
  CoordinateRing R K.len ι ⧸ (RingHom.ker (augmentation R K.len ι).toRingHom ^ (order + 1))

variable (ι) in
/-- The quotient map from the coordinate ring in degree `K` to its order-`order` truncation. -/
abbrev truncation (order : ℕ) (K : SimplexCategory) :
    CoordinateRing R K.len ι →ₐ[R] TruncatedCoordinateRing R ι order K :=
  Ideal.Quotient.mkₐ R _

/-- The order-`order` algebra map induced by `reindex R θ` on the two quotients. -/
def truncatedReindex (order : ℕ) {K L : SimplexCategory} (θ : K ⟶ L) :
    TruncatedCoordinateRing R ι order K →ₐ[R] TruncatedCoordinateRing R ι order L :=
  Ideal.quotientMapₐ _ (reindex R θ)
    (Ideal.map_le_iff_le_comap.mp (map_ker_augmentation_pow_le R θ (order + 1)))

/-- The quotient projections commute with the original and truncated coordinate substitutions. -/
theorem truncatedReindex_comp_truncation (order : ℕ) {K L : SimplexCategory} (θ : K ⟶ L) :
    (truncatedReindex (ι := ι) R order θ).comp (truncation R ι order K) =
      (truncation R ι order L).comp (reindex R θ) :=
  Ideal.quotient_map_comp_mkₐ _ _ _

/-- A truncated block coordinate maps to the difference of the images of its vertex and of
vertex zero, both taken in the target quotient. -/
@[simp]
theorem truncatedReindex_coord (order : ℕ) {K L : SimplexCategory} (θ : K ⟶ L)
    (b : Fin K.len) (i : ι) :
    truncatedReindex R order θ (truncation R ι order K (coord R b i)) =
      truncation R ι order L (vertex R (θ.toOrderHom b.succ) i) -
        truncation R ι order L (vertex R (θ.toOrderHom 0) i) := by
  rw [← AlgHom.comp_apply, truncatedReindex_comp_truncation, AlgHom.comp_apply,
    reindex_coord, map_sub]

/-- Truncated reindexing along an identity is the identity on the quotient algebra. -/
@[simp]
theorem truncatedReindex_id (order : ℕ) (K : SimplexCategory) :
    truncatedReindex (ι := ι) R order (𝟙 K) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  change (truncatedReindex R order (𝟙 K)).comp (truncation R ι order K) = _
  rw [truncatedReindex_comp_truncation, reindex_id]
  rfl

/-- Truncated reindexing of a simplex composite is the covariant composite of the
induced quotient maps. -/
theorem truncatedReindex_comp (order : ℕ) {K L M : SimplexCategory}
    (θ : K ⟶ L) (φ : L ⟶ M) :
    truncatedReindex (ι := ι) R order (θ ≫ φ) =
      (truncatedReindex R order φ).comp (truncatedReindex R order θ) := by
  apply Ideal.Quotient.algHom_ext
  change (truncatedReindex R order (θ ≫ φ)).comp (truncation R ι order K) =
    ((truncatedReindex R order φ).comp (truncatedReindex R order θ)).comp
      (truncation R ι order K)
  apply AlgHom.ext
  intro x
  simp only [AlgHom.comp_apply]
  have square (A B : SimplexCategory) (f : A ⟶ B) (y : CoordinateRing R A.len ι) :
      truncatedReindex R order f (truncation R ι order A y) =
        truncation R ι order B (reindex R f y) :=
    AlgHom.congr_fun (truncatedReindex_comp_truncation (ι := ι) R order f) y
  rw [square K M (θ ≫ φ), square K L θ, square L M φ, reindex_comp, AlgHom.comp_apply]

variable (ι) in
/-- The cosimplicial algebra of coordinates modulo the `(order + 1)`st augmentation-kernel
power in each degree, with the induced quotient maps on simplex morphisms. -/
def truncatedCosimplicial (order : ℕ) : CosimplicialObject (CommAlgCat.{max u v} R) where
  obj K := CommAlgCat.of R (TruncatedCoordinateRing R ι order K)
  map θ := CommAlgCat.ofHom (truncatedReindex R order θ)
  map_id K := by
    apply CommAlgCat.hom_ext
    exact truncatedReindex_id R order K
  map_comp θ φ := by
    apply CommAlgCat.hom_ext
    exact truncatedReindex_comp R order θ φ

variable (ι) in
/-- The natural transformation whose component in each simplex degree is the quotient
projection to order `order`. -/
def truncationNatTrans (order : ℕ) : cosimplicial R ι ⟶ truncatedCosimplicial R ι order where
  app K := CommAlgCat.ofHom (truncation R ι order K)
  naturality K L θ := by
    apply CommAlgCat.hom_ext
    exact (truncatedReindex_comp_truncation R order θ).symm

end PairwiseNeighbour
