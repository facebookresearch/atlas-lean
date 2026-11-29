/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.UnitalBound
public import MathlibExt.Analysis.InnerProductSpace.Operator.LpDiagonal

/-!
# Bounded linear maps from families of unital CP maps

Unital completely positive maps from a complex C-star algebra to operators
on complete Hilbert spaces define a bounded family of values and a diagonal
map on the Hilbert sum. This complex-linear map preserves the unit and is
contractive. The family index may be arbitrary or empty, with zero fibres allowed.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra ENNReal

namespace CompletelyPositiveMap

universe uA uI uH
variable {A : Type uA} [CStarAlgebra A]
variable {I : Type uI} {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- Let A be a complex C-star algebra and Hᵢ an arbitrary family of complete complex inner product
spaces. Unital CP maps φᵢ : A → B(Hᵢ) define the complex-linear bounded-family map a ↦ (φᵢ(a))
in lp∞. -/
def hilbertFamilyLinearMap
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hUnit : ∀ i, phi i 1 = 1) :
    A →ₗ[ℂ] lp (fun i => H i →L[ℂ] H i) ∞ where
  toFun a := ⟨fun i => phi i a, by
    change BddAbove (Set.range fun i => ‖phi i a‖)
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact norm_canonical_apply_le_of_unital (phi i) (hUnit i) a⟩
  map_add' a b := by
    apply lp.ext
    funext i
    exact map_add (phi i) a b
  map_smul' c a := by
    apply lp.ext
    funext i
    exact map_smul (phi i) c a

/-- For a complex C-star algebra A, complete complex inner product spaces Hᵢ, and unital CP maps
φᵢ : A → B(Hᵢ), the bounded-family map evaluates at a and i to φᵢ(a). -/
@[simp]
theorem hilbertFamilyLinearMap_apply
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1)
    (a : A) (i : I) : hilbertFamilyLinearMap phi hUnit a i = phi i a := rfl

/-- For a complex C-star algebra A and unital CP maps into operators on complete complex inner
product spaces Hᵢ, the lp∞ norm of the family (φᵢ(a)) is at most ‖a‖. The index may be empty. -/
theorem norm_hilbertFamilyLinearMap_apply_le
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) (a : A) :
    ‖hilbertFamilyLinearMap phi hUnit a‖ ≤ ‖a‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg a)
  intro i
  exact norm_canonical_apply_le_of_unital (phi i) (hUnit i) a

/-- For a complex C-star algebra A and an arbitrary family of complete complex inner product
spaces Hᵢ, unital CP maps φᵢ : A → B(Hᵢ) define a complex-linear map from A to operators on lp
H 2 by coordinatewise action. -/
def hilbertSumLinearMap
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    A →ₗ[ℂ] (lp H 2 →L[ℂ] lp H 2) :=
  (LinearMap.ofClass (lp.operatorDiagonalStarAlgHom (H := H)) :
      lp (fun i => H i →L[ℂ] H i) ∞ →ₗ[ℂ] (lp H 2 →L[ℂ] lp H 2)).comp
    (hilbertFamilyLinearMap phi hUnit)

/-- For unital CP maps from a complex C-star algebra A to operators on complete complex inner
product spaces Hᵢ, any a ∈ A and z ∈ lp H 2 satisfy (Φ(a)z)ᵢ = φᵢ(a)(zᵢ). -/
@[simp]
theorem hilbertSumLinearMap_apply
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1)
    (a : A) (z : lp H 2) (i : I) : hilbertSumLinearMap phi hUnit a z i = phi i a (z i) :=
  rfl

/-- For a complex C-star algebra A and unital CP maps into operators on complete complex inner
product spaces Hᵢ, their diagonal linear map Φ satisfies ‖Φ(a)‖ ≤ ‖a‖ for every a. -/
theorem norm_hilbertSumLinearMap_apply_le
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) (a : A) :
    ‖hilbertSumLinearMap phi hUnit a‖ ≤ ‖a‖ :=
  (lp.norm_operatorDiagonal_le (hilbertFamilyLinearMap phi hUnit a)).trans
    (norm_hilbertFamilyLinearMap_apply_le phi hUnit a)

/-- For unital CP maps from a complex C-star algebra A into operators on complete complex inner
product spaces Hᵢ, the diagonal linear map sends 1 in A to the identity operator on lp H 2.
Zero fibres are allowed. -/
@[simp]
theorem hilbertSumLinearMap_one
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    hilbertSumLinearMap phi hUnit 1 = 1 := by
  ext z i
  change phi i 1 (z i) = z i
  rw [hUnit i]
  rfl

/-- For a complex C-star algebra A and an arbitrary family of complete complex inner product
spaces Hᵢ, the diagonal linear map obtained from unital CP maps A → B(Hᵢ) is continuous. -/
theorem continuous_hilbertSumLinearMap
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    Continuous (hilbertSumLinearMap phi hUnit) :=
  ((hilbertSumLinearMap phi hUnit).mkContinuous 1 (fun a => by
    simpa only [one_mul] using norm_hilbertSumLinearMap_apply_le phi hUnit a)).continuous

end CompletelyPositiveMap
