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

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.HilbertSumLinear
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Basic
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.LpPositive

/-!
# Completely positive maps on Hilbert sums

A family of unital completely positive maps into operators on complete Hilbert
spaces defines a unital completely positive map on their Hilbert sum. The map
has the original coordinate action, is contractive, and is continuous. All
orders and norms are the canonical C-star structures. Family indices are arbitrary,
zero fibres are allowed, and complete positivity includes every finite matrix size.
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

/-- For a complex C-star algebra A and an arbitrary family of complete complex inner product
spaces Hᵢ, unital CP maps φᵢ : A → B(Hᵢ) define the CP map a ↦ (φᵢ(a)) into bounded operator
families, with canonical spectral orders. -/
def hilbertFamily
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    Canonical A (lp (fun i => H i →L[ℂ] H i) ∞) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder (lp (fun i => H i →L[ℂ] H i) ∞) :=
    CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp (fun i => H i →L[ℂ] H i) ∞) :=
    CStarAlgebra.spectralOrderedRing _
  exact
    { toLinearMap := hilbertFamilyLinearMap phi hUnit
      map_cstarMatrix_nonneg' := fun k M hM => by
        apply CStarMatrix.nonneg_of_lpCoordinate_nonneg
        intro i
        let : PartialOrder (H i →L[ℂ] H i) := CStarAlgebra.spectralOrder _
        let : StarOrderedRing (H i →L[ℂ] H i) := CStarAlgebra.spectralOrderedRing _
        have h := (phi i).map_cstarMatrix_nonneg M hM
        have hCoordinate :
            CStarMatrix.lpCoordinate (M.map (hilbertFamilyLinearMap phi hUnit)) i =
              M.map (phi i) := by
          apply CStarMatrix.ext
          intro a b
          rfl
        rw [hCoordinate]
        exact h }

/-- For a complex C-star algebra A, complete complex inner product spaces Hᵢ, and unital CP maps
φᵢ : A → B(Hᵢ), the CP bounded-family map evaluates at a and i to φᵢ(a). -/
@[simp]
theorem hilbertFamily_apply
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1)
    (a : A) (i : I) : hilbertFamily phi hUnit a i = phi i a := rfl

/-- For a complex C-star algebra A and an arbitrary family of complete complex inner product
spaces Hᵢ, unital CP maps φᵢ : A → B(Hᵢ) induce a CP map A → B(lp H 2) by diagonal action.
Canonical C-star orders are used. -/
def hilbertSum
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    Canonical A (lp H 2 →L[ℂ] lp H 2) := by
  letI : PartialOrder A := CStarAlgebra.spectralOrder A
  letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  letI : PartialOrder (lp (fun i => H i →L[ℂ] H i) ∞) :=
    CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp (fun i => H i →L[ℂ] H i) ∞) :=
    CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrderedRing _
  exact CompletelyPositiveMap.comp
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap lp.operatorDiagonalStarAlgHom)
    (hilbertFamily phi hUnit)

/-- For unital CP maps from a complex C-star algebra A into operators on complete complex inner
product spaces Hᵢ, their Hilbert-sum CP map satisfies (Φ(a)z)ᵢ = φᵢ(a)(zᵢ) for every a, vector
z ∈ lp H 2, and index i. -/
@[simp]
theorem hilbertSum_apply
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1)
    (a : A) (z : lp H 2) (i : I) : hilbertSum phi hUnit a z i = phi i a (z i) := rfl

/-- For a complex C-star algebra A and unital CP maps into operators on complete complex inner
product spaces Hᵢ, the underlying complex-linear map of their CP Hilbert sum is the diagonal
linear map. -/
theorem hilbertSum_toLinearMap
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    letI : PartialOrder A := CStarAlgebra.spectralOrder A
    letI : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    letI : PartialOrder (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrder _
    letI : StarOrderedRing (lp H 2 →L[ℂ] lp H 2) := CStarAlgebra.spectralOrderedRing _
    (hilbertSum phi hUnit).toLinearMap = hilbertSumLinearMap phi hUnit := rfl

/-- For unital CP maps from a complex C-star algebra A into operators on complete complex inner
product spaces Hᵢ, the Hilbert-sum CP map sends 1 to the identity on lp H 2. Empty indices and
zero fibres are allowed. -/
theorem hilbertSum_one
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    hilbertSum phi hUnit 1 = 1 :=
  hilbertSumLinearMap_one phi hUnit

/-- For a complex C-star algebra A and unital CP maps into operators on complete complex inner
product spaces Hᵢ, their Hilbert-sum CP map satisfies ‖Φ(a)‖ ≤ ‖a‖ for every a ∈ A. -/
theorem norm_hilbertSum_apply_le
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) (a : A) :
    ‖hilbertSum phi hUnit a‖ ≤ ‖a‖ :=
  norm_hilbertSumLinearMap_apply_le phi hUnit a

/-- For a complex C-star algebra A and an arbitrary family of complete complex inner product
spaces Hᵢ, the CP Hilbert-sum map obtained from unital CP maps A → B(Hᵢ) is continuous. -/
theorem continuous_hilbertSum
    (phi : ∀ i, Canonical A (H i →L[ℂ] H i)) (hUnit : ∀ i, phi i 1 = 1) :
    Continuous (hilbertSum phi hUnit) :=
  continuous_hilbertSumLinearMap phi hUnit

end CompletelyPositiveMap
