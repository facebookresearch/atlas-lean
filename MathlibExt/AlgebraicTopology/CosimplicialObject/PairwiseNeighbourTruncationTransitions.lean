/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourAugmentationFiltration

/-!
# Order transitions for pairwise-neighbour coordinate truncations

Decreasing the truncation order enlarges the ideal being quotiented out. The resulting
quotient maps commute with the cosimplicial reindexing. At an individual simplex, once the
order is at least the number of displacement blocks, the quotient projection is invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v)
variable {lower middle upper : ℕ}

/-- The quotient map from order `upper` to order `lower` at `K`, induced by inclusion of the
`(upper + 1)`st power of the augmentation kernel in its `(lower + 1)`st power. -/
def orderTransition (h : lower ≤ upper) (K : SimplexCategory) :
    TruncatedCoordinateRing R ι upper K →ₐ[R] TruncatedCoordinateRing R ι lower K :=
  Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

/-- The order transition sends the class of any element `x` to the class of the same `x`
at the lower order, in particular for every block coordinate. -/
@[simp]
theorem orderTransition_apply (h : lower ≤ upper) (K : SimplexCategory)
    (x : CoordinateRing R K.len ι) :
    orderTransition R ι h K (truncation R ι upper K x) = truncation R ι lower K x := rfl

/-- The transition from an order to itself is the identity algebra map. -/
@[simp]
theorem orderTransition_refl (order : ℕ) (K : SimplexCategory) :
    orderTransition R ι (le_refl order) K = AlgHom.id R _ :=
  Ideal.Quotient.factorₐ_refl _

/-- Decreasing the order in two steps gives the same algebra map as decreasing it in one step. -/
theorem orderTransition_trans (h₁ : lower ≤ middle) (h₂ : middle ≤ upper) (K : SimplexCategory) :
    (orderTransition R ι h₁ K).comp (orderTransition R ι h₂ K) =
      orderTransition R ι (h₁.trans h₂) K := by
  unfold orderTransition
  rw [Ideal.Quotient.factorₐ_comp]

private theorem truncatedReindex_apply (order : ℕ) {K L : SimplexCategory} (θ : K ⟶ L)
    (x : CoordinateRing R K.len ι) :
    truncatedReindex R order θ (truncation R ι order K x) =
      truncation R ι order L (reindex R θ x) :=
  AlgHom.congr_fun (truncatedReindex_comp_truncation (ι := ι) R order θ) x

/-- Order transition and the induced coordinate substitution along any simplex map commute. -/
theorem orderTransition_naturality (h : lower ≤ upper) {K L : SimplexCategory} (θ : K ⟶ L) :
    (orderTransition R ι h L).comp (truncatedReindex R upper θ) =
      (truncatedReindex R lower θ).comp (orderTransition R ι h K) := by
  apply Ideal.Quotient.algHom_ext
  apply AlgHom.ext
  intro x
  change orderTransition R ι h L (truncatedReindex R upper θ (truncation R ι upper K x)) =
    truncatedReindex R lower θ (orderTransition R ι h K (truncation R ι upper K x))
  rw [truncatedReindex_apply R ι, orderTransition_apply, orderTransition_apply,
    truncatedReindex_apply R ι]

/-- The natural transformation between the fixed-order cosimplicial algebras whose components
are the quotient maps decreasing the order. -/
def orderTransitionNatTrans (h : lower ≤ upper) :
    truncatedCosimplicial R ι upper ⟶ truncatedCosimplicial R ι lower where
  app K := CommAlgCat.ofHom (orderTransition R ι h K)
  naturality _ _ θ := by
    apply CommAlgCat.hom_ext
    exact orderTransition_naturality R ι h θ

/-- The order transition natural transformation at a single order is the identity. -/
@[simp]
theorem orderTransitionNatTrans_refl (order : ℕ) :
    orderTransitionNatTrans R ι (le_refl order) = 𝟙 _ := by
  apply NatTrans.ext
  funext K
  apply CommAlgCat.hom_ext
  exact orderTransition_refl R ι order K

/-- Order transition natural transformations compose in the direction of decreasing order. -/
theorem orderTransitionNatTrans_trans (h₁ : lower ≤ middle) (h₂ : middle ≤ upper) :
    orderTransitionNatTrans R ι h₂ ≫ orderTransitionNatTrans R ι h₁ =
      orderTransitionNatTrans R ι (h₁.trans h₂) := by
  apply NatTrans.ext
  funext K
  apply CommAlgCat.hom_ext
  exact orderTransition_trans R ι h₁ h₂ K

/-- If `K` has at most `order` displacement blocks, its `(order + 1)`st augmentation-kernel
power is zero. -/
theorem ker_power_eq_bot_of_len_le {order : ℕ} {K : SimplexCategory}
    (h : K.len ≤ order) : RingHom.ker (augmentation R K.len ι).toRingHom ^ (order + 1) = ⊥ :=
  bot_unique ((Ideal.pow_le_pow_right (Nat.succ_le_succ h)).trans
    (ker_augmentation_pow_eq_bot R K.len ι).le)

/-- At a simplex `K` with at most `order` displacement blocks, the order truncation is
isomorphic to its original coordinate algebra. The isomorphism takes a quotient class to
its representative in the coordinate algebra. -/
def truncationEquivOfLenLE {order : ℕ} {K : SimplexCategory} (h : K.len ≤ order) :
    TruncatedCoordinateRing R ι order K ≃ₐ[R] CoordinateRing R K.len ι :=
  (Ideal.quotientEquivAlgOfEq R (ker_power_eq_bot_of_len_le R ι h)).trans
    (AlgEquiv.quotientBot R _)

/-- At an order at least the number of blocks of `K`, the inverse of the quotient projection
sends the class of `x` to `x`. -/
@[simp]
theorem truncationEquivOfLenLE_apply {order : ℕ} {K : SimplexCategory} (h : K.len ≤ order)
    (x : CoordinateRing R K.len ι) :
    truncationEquivOfLenLE R ι h (truncation R ι order K x) = x := rfl

/-- At an order at least the number of blocks of `K`, the inverse direction of the equivalence
from the truncation to the original coordinates is the literal quotient projection. -/
theorem truncationEquivOfLenLE_symm_toAlgHom {order : ℕ} {K : SimplexCategory}
    (h : K.len ≤ order) :
    (truncationEquivOfLenLE R ι h).symm.toAlgHom = truncation R ι order K := by
  apply AlgHom.ext
  intro x
  apply (truncationEquivOfLenLE R ι h).injective
  exact (AlgEquiv.apply_symm_apply _ _).trans (truncationEquivOfLenLE_apply R ι h x).symm

end PairwiseNeighbour
