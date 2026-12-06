/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.CosimplicialObject.PairwiseNeighbourTruncatedPoints
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The square-zero algebra of first-order pairwise-neighbour coordinates

The order-one quotient of a based pairwise-neighbour coordinate ring is the trivial
square-zero extension of the base by the free module on displacement coordinates.
The coordinate in block `b` and direction `i` is the corresponding basis vector in
the square-zero summand. Evaluation at the zero tuple is the scalar projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

universe u v

variable (R : Type u) [CommRing R] (ι : Type v) (K : SimplexCategory)

local notation "Q" => TruncatedCoordinateRing R ι 1 K
local notation "π₁" => truncation R ι 1 K
local notation "E" => TrivSqZeroExt R ((Fin K.len × ι) →₀ R)

/-- Every product of two projected coordinates in the order-one quotient is zero, even for
coordinates in different displacement blocks. -/
theorem firstOrder_coord_mul (b c : Fin K.len) (i j : ι) :
    π₁ (coord R b i) * π₁ (coord R c j) = 0 := by
  rw [← map_mul]
  have h : coord R b i * coord R c j ∈ RingHom.ker (augmentation R K.len ι).toRingHom ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr (augmentation_coord R K.len ι b i))
      (RingHom.mem_ker.mpr (augmentation_coord R K.len ι c j))
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

/-- The map from the order-one quotient to the native square-zero extension, taking each
block coordinate to its basis vector in the square-zero summand. -/
def firstOrderToSquareZero : Q →ₐ[R] E := by
  let p : Fin (K.len + 1) → ι → E :=
    Fin.cases (fun _ ↦ 0) (fun b i ↦ TrivSqZeroExt.inr (Finsupp.single (b, i) 1))
  have hp : IsBasedPairwise p := by
    apply isBasedPairwise_iff.mpr
    exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ TrivSqZeroExt.inr_mul_inr R _ _,
      fun _ _ _ _ _ ↦ by simp [p]⟩
  have hv : DisplacementProductsVanish 1 p := by
    intro a
    rw [Fin.prod_univ_two]
    exact TrivSqZeroExt.inr_mul_inr R _ _
  exact liftTruncated R 1 hp hv

/-- The image of a projected block coordinate is its unit basis vector. -/
@[simp]
theorem firstOrderToSquareZero_coord (b : Fin K.len) (i : ι) :
    firstOrderToSquareZero R ι K (π₁ (coord R b i)) =
      TrivSqZeroExt.inr (Finsupp.single (b, i) 1) := by
  unfold firstOrderToSquareZero
  exact liftTruncated_vertex R 1 _ _ b.succ i

/-- The linear map sending each unit basis vector to the corresponding projected coordinate. -/
def firstOrderLinearCombination : ((Fin K.len × ι) →₀ R) →ₗ[R] Q :=
  Finsupp.linearCombination R (fun bi ↦ π₁ (coord R bi.1 bi.2))

/-- A coefficient on one block coordinate is sent to that scalar times the projected
coordinate. -/
@[simp]
theorem firstOrderLinearCombination_single (bi : Fin K.len × ι) (r : R) :
    firstOrderLinearCombination R ι K (Finsupp.single bi r) = r • π₁ (coord R bi.1 bi.2) :=
  Finsupp.linearCombination_single R r bi

/-- Any two linear combinations of projected coordinates multiply to zero. -/
theorem firstOrderLinearCombination_mul (x y : (Fin K.len × ι) →₀ R) :
    firstOrderLinearCombination R ι K x * firstOrderLinearCombination R ι K y = 0 := by
  let s : Set Q := Set.range (fun bi : Fin K.len × ι ↦ π₁ (coord R bi.1 bi.2))
  let I : Ideal Q := Ideal.span s
  have mem (z : (Fin K.len × ι) →₀ R) : firstOrderLinearCombination R ι K z ∈ I := by
    change firstOrderLinearCombination R ι K z ∈ I.restrictScalars R
    rw [firstOrderLinearCombination, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ (fun bi _ ↦
      Submodule.smul_mem (I.restrictScalars R) _ (Ideal.subset_span ⟨bi, rfl⟩))
  have hz : I * I ≤ ⊥ := by
    change Ideal.span s * Ideal.span s ≤ ⊥
    have : (Ideal.span s).IsTwoSided := ⟨fun {z} a hz ↦
      (mul_comm a z) ▸ Ideal.mul_mem_left (Ideal.span s) a hz⟩
    rw [Ideal.span_mul_span s s, Ideal.span_le]
    rintro _ ⟨_, ⟨⟨b, i⟩, rfl⟩, _, ⟨⟨c, j⟩, rfl⟩, rfl⟩
    exact Ideal.mem_bot.mpr (firstOrder_coord_mul R ι K b c i j)
  exact Ideal.mem_bot.mp (hz (Ideal.mul_mem_mul (mem x) (mem y)))

/-- The map from the native square-zero extension to the order-one quotient, taking its
square-zero summand to the linear combinations of projected coordinates. -/
def squareZeroToFirstOrder : E →ₐ[R] Q :=
  TrivSqZeroExt.liftEquivOfComm
    ⟨firstOrderLinearCombination R ι K, firstOrderLinearCombination_mul R ι K⟩

/-- On the square-zero summand the map to the quotient is the coordinate linear combination. -/
@[simp]
theorem squareZeroToFirstOrder_inr (x : (Fin K.len × ι) →₀ R) :
    squareZeroToFirstOrder R ι K (TrivSqZeroExt.inr x) = firstOrderLinearCombination R ι K x := by
  rw [squareZeroToFirstOrder, TrivSqZeroExt.liftEquivOfComm_apply, TrivSqZeroExt.lift_apply_inr]

/-- A unit basis vector maps to the corresponding projected block coordinate. -/
@[simp]
theorem squareZeroToFirstOrder_single (b : Fin K.len) (i : ι) :
    squareZeroToFirstOrder R ι K (TrivSqZeroExt.inr (Finsupp.single (b, i) 1)) =
      π₁ (coord R b i) := by
  rw [squareZeroToFirstOrder_inr, firstOrderLinearCombination_single, one_smul]

/-- The forward map takes a scalar in the coordinate ring to that scalar in the extension. -/
@[simp]
theorem firstOrderToSquareZero_scalar (r : R) :
    firstOrderToSquareZero R ι K (π₁ (algebraMap R (CoordinateRing R K.len ι) r)) =
      (TrivSqZeroExt.inl r : E) := by
  rw [AlgHom.commutes, AlgHom.commutes]
  rfl

/-- The inverse map takes the scalar summand to the scalar in the order-one quotient. -/
@[simp]
theorem squareZeroToFirstOrder_inl (r : R) :
    squareZeroToFirstOrder R ι K (TrivSqZeroExt.inl r) =
      π₁ (algebraMap R (CoordinateRing R K.len ι) r) := by
  rw [AlgHom.commutes]
  exact (squareZeroToFirstOrder R ι K).commutes r

/-- The order-one coordinate quotient is the trivial square-zero extension by the free
module on the displacement coordinates. -/
def firstOrderSquareZeroEquiv : Q ≃ₐ[R] E := by
  refine AlgEquiv.ofAlgHom (firstOrderToSquareZero R ι K) (squareZeroToFirstOrder R ι K) ?_ ?_
  · apply TrivSqZeroExt.algHom_ext
    have h : (firstOrderToSquareZero R ι K).toLinearMap.comp
        (firstOrderLinearCombination R ι K) = TrivSqZeroExt.inrHom R _ := by
      apply Finsupp.lhom_ext
      rintro ⟨b, i⟩ r
      simp only [LinearMap.comp_apply, firstOrderLinearCombination_single,
        AlgHom.toLinearMap_apply, map_smul, firstOrderToSquareZero_coord]
      change r • (TrivSqZeroExt.inrHom R _) (Finsupp.single (b, i) 1) =
        (TrivSqZeroExt.inrHom R _) (Finsupp.single (b, i) r)
      rw [← (TrivSqZeroExt.inrHom R _).map_smul]
      simp
    intro x
    rw [AlgHom.comp_apply, squareZeroToFirstOrder_inr]
    exact LinearMap.congr_fun h x
  · apply Ideal.Quotient.algHom_ext
    apply algHom_ext R
    intro b i
    change squareZeroToFirstOrder R ι K (firstOrderToSquareZero R ι K (π₁ (coord R b i))) = _
    rw [firstOrderToSquareZero_coord, squareZeroToFirstOrder_single]
    rfl

/-- The forward map of the equivalence is the descended coordinate evaluation. -/
@[simp]
theorem firstOrderSquareZeroEquiv_apply (x : Q) :
    firstOrderSquareZeroEquiv R ι K x = firstOrderToSquareZero R ι K x := rfl

/-- The inverse map of the equivalence is the scalar and coordinate-linear-combination map. -/
@[simp]
theorem firstOrderSquareZeroEquiv_symm_apply (x : E) :
    (firstOrderSquareZeroEquiv R ι K).symm x = squareZeroToFirstOrder R ι K x := rfl

/-- The scalar projection of the square-zero extension, composed with the equivalence and
original quotient projection, is evaluation at the zero tuple. -/
theorem fst_comp_firstOrderSquareZeroEquiv :
    ((TrivSqZeroExt.fstHom R R _).comp (firstOrderSquareZeroEquiv R ι K).toAlgHom).comp π₁ =
      augmentation R K.len ι := by
  apply algHom_ext R
  intro b i
  change (firstOrderToSquareZero R ι K (π₁ (coord R b i))).fst = _
  rw [firstOrderToSquareZero_coord, TrivSqZeroExt.fst_inr, augmentation_coord]

end PairwiseNeighbour
