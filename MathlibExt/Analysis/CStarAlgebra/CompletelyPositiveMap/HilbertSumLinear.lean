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

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.Canonical
public import MathlibExt.Analysis.CStarAlgebra.CStarMatrix.LpPositive
public import MathlibExt.Analysis.CStarAlgebra.HilbertDirectSum

/-!
# Contractive linear maps from nonunital CP families

For nonunital C-star algebras A and Bᵢ, CP maps φᵢ with the uniform contraction
bound ‖φᵢ(a)‖≤‖a‖ define the linear bounded-family map a↦(φᵢ(a)) in lp∞.
Operator-valued families act on the Hilbert sum through the existing Hilbert
direct-sum representation of coordinate evaluation. Only the specialized unit
lemmas use unital A and φᵢ(1)=1. Arbitrary and empty index types, zero algebras,
zero Hilbert fibres and independent universes retain their canonical norms.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped CStarAlgebra ENNReal

namespace CompletelyPositiveMap

universe uA uI uB uH
variable {I : Type uI}

section NonUnital
variable {A : Type uA} [NonUnitalCStarAlgebra A]

section Family
variable {B : I → Type uB} [∀ i, NonUnitalCStarAlgebra (B i)]

/-- For nonunital C-star algebras A,Bᵢ and CP contractions φᵢ, the bounded
family map sends a to (φᵢ(a))ᵢ with the original lp∞ norm. -/
def lpFamilyLinearMap (phi : ∀ i, Canonical A (B i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : A →ₗ[ℂ] lp B ∞ where
  toFun a := ⟨fun i => phi i a, by
    change BddAbove (Set.range fun i => ‖phi i a‖)
    refine ⟨‖a‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hBound i a⟩
  map_add' a b := by
    apply lp.ext
    funext i
    exact map_add (phi i) a b
  map_smul' c a := by
    apply lp.ext
    funext i
    exact map_smul (phi i) c a

/-- The bounded-family map has coordinate φᵢ(a) for every a and i. -/
@[simp]
theorem lpFamilyLinearMap_apply (phi : ∀ i, Canonical A (B i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) (i : I) :
    lpFamilyLinearMap phi hBound a i = phi i a := rfl

/-- If the coordinate maps satisfy `∀ i a, ‖phi i a‖ ≤ ‖a‖` (the hypothesis `hBound`), then the
original lp∞ norm of the CP family value is at most ‖a‖, including an empty index type. -/
theorem norm_lpFamilyLinearMap_apply_le (phi : ∀ i, Canonical A (B i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) :
    ‖lpFamilyLinearMap phi hBound a‖ ≤ ‖a‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg a)
  intro i
  exact hBound i a
end Family

section Hilbert
variable {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- CP contractions into operators on complete Hilbert spaces give a linear
map into operators on lp H 2 through the canonical coordinate representation. -/
def hilbertSumLinearMap (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : A →ₗ[ℂ] (lp H 2 →L[ℂ] lp H 2) :=
  (LinearMap.ofClass (NonUnitalStarAlgHom.hilbertDirectSum
    (fun i => lp.evalNonUnitalStarAlgHom (B := fun j => H j →L[ℂ] H j) i)) :
      lp (fun i => H i →L[ℂ] H i) ∞ →ₗ[ℂ] (lp H 2 →L[ℂ] lp H 2)).comp
    (lpFamilyLinearMap phi hBound)

/-- The Hilbert-sum linear map has coordinates (Φ(a)z)ᵢ=φᵢ(a)(zᵢ). -/
@[simp]
theorem hilbertSumLinearMap_apply (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) (z : lp H 2) (i : I) :
    hilbertSumLinearMap phi hBound a z i = phi i a (z i) := rfl

/-- If the coordinate maps satisfy `∀ i a, ‖phi i a‖ ≤ ‖a‖` (the hypothesis `hBound`), then the
Hilbert-sum linear map is contractive for the original Hilbert norm. -/
theorem norm_hilbertSumLinearMap_apply_le (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (a : A) :
    ‖hilbertSumLinearMap phi hBound a‖ ≤ ‖a‖ :=
  (NonUnitalStarAlgHom.norm_apply_le
    (NonUnitalStarAlgHom.hilbertDirectSum
      (fun i => lp.evalNonUnitalStarAlgHom (B := fun j => H j →L[ℂ] H j) i))
    (lpFamilyLinearMap phi hBound a)).trans
      (norm_lpFamilyLinearMap_apply_le phi hBound a)

/-- The bound-based Hilbert-sum linear map is continuous. -/
theorem continuous_hilbertSumLinearMap (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) : Continuous (hilbertSumLinearMap phi hBound) :=
  ((hilbertSumLinearMap phi hBound).mkContinuous 1 (fun a => by
    simpa only [one_mul] using norm_hilbertSumLinearMap_apply_le phi hBound a)).continuous
end Hilbert
end NonUnital

section Unit
variable {A : Type uA} [CStarAlgebra A]
variable {H : I → Type uH}
variable [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
variable [∀ i, CompleteSpace (H i)]

/-- When A and the coordinate maps preserve one, the constructed sum sends
one to the identity on the same lp H 2, including empty and zero fibres. -/
@[simp]
theorem hilbertSumLinearMap_one (phi : ∀ i, Canonical A (H i →L[ℂ] H i))
    (hBound : ∀ i a, ‖phi i a‖ ≤ ‖a‖) (hUnit : ∀ i, phi i 1 = 1) :
    hilbertSumLinearMap phi hBound 1 = 1 := by
  ext z i
  change phi i 1 (z i) = z i
  rw [hUnit i]
  rfl
end Unit

end CompletelyPositiveMap
