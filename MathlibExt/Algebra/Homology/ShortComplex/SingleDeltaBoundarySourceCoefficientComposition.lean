/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SingleDeltaBoundaryExactCoefficientTransport

/-!
# Actual source/coefficient composition of original higher boundaries

An actual source morphism and an exact coefficient transformation give the
canonical mapped-original boundary square. Two source steps and two coefficient
steps compose to the same original square, and the native map on boundary-kernel
quotients respects these compositions. No abstract global centralizer, duplicate
Ext source factory or artificial graded-ring presentation is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC uD vD tD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{tD} D]
  {S T U : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
  (E G H : C ⥤ D) [E.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (P : DerivedCategory D) (n m : ℤ) (hnm : n + 1 = m)

/-- **Composed actual source and coefficient maps give the direct original boundary square.**
For φ:S→T,ψ:T→U,τ:E→G and υ:G→H, use the actual composite source
φ;ψ and coefficient τ;υ. The endpoint map is E(φᵢ;ψᵢ);τUᵢ;υUᵢ.
The native boundary of S.map E intertwines this original third/first pair
with the boundary of U.map H, for every integer n+1=m.

Source: derived here.
-/
theorem singleDeltaBoundary_joint_source_coefficient_comp
    (φ : S ⟶ T) (ψ : T ⟶ U) (τ : E ⟶ G) (υ : G ⟶ H)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact E) P n m hnm x ≫
        ((singleFunctor D 0).map
          (E.map (φ.τ₁ ≫ ψ.τ₁) ≫ τ.app U.X₁ ≫ υ.app U.X₁))⟦m⟧' =
      singleDeltaBoundary (hU.map_of_exact H) P n m hnm
        (x ≫ ((singleFunctor D 0).map
          (E.map (φ.τ₃ ≫ ψ.τ₃) ≫ τ.app U.X₃ ≫ υ.app U.X₃))⟦n⟧') := by
  simpa only [ShortComplex.Hom.comp, NatTrans.comp_app, Category.assoc] using
    singleDeltaBoundary_joint_mapExact_naturality E H hS hU P n m hnm
      (φ ≫ ψ) (τ ≫ υ) x

/-- **The actual successive endpoint coefficients equal the direct composite endpoint.**
For actual φ,ψ,τ,υ, the successive endpoint map
Eφᵢ;τTᵢ;Gψᵢ;υUᵢ equals E(φᵢ;ψᵢ);τUᵢ;υUᵢ.
The original τ naturality at ψᵢ proves the equality, retaining all source
and coefficient order without an additional commuting-square hypothesis.

Source: derived here.
-/
theorem singleDeltaBoundary_endpoint_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (τ : E ⟶ G) (υ : G ⟶ H) :
    (E.map φ.τ₃ ≫ τ.app T.X₃) ≫ (G.map ψ.τ₃ ≫ υ.app U.X₃) =
      E.map (φ.τ₃ ≫ ψ.τ₃) ≫ τ.app U.X₃ ≫ υ.app U.X₃ := by
  rw [E.map_comp]
  simp only [Category.assoc]
  rw [← τ.naturality_assoc ψ.τ₃]

/-- **The successive first-endpoint coefficients have the same original composition law.**
For actual φ,ψ,τ,υ, the first-endpoint map obeys the same source/coefficient
composition identity as the third endpoint. Its later shift by m preserves
this exact ordinary composition, without an extra scalar or opposite-order change.

Source: derived here.
-/
theorem singleDeltaBoundary_first_endpoint_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (τ : E ⟶ G) (υ : G ⟶ H) :
    (E.map φ.τ₁ ≫ τ.app T.X₁) ≫ (G.map ψ.τ₁ ≫ υ.app U.X₁) =
      E.map (φ.τ₁ ≫ ψ.τ₁) ≫ τ.app U.X₁ ≫ υ.app U.X₁ := by
  rw [E.map_comp]
  simp only [Category.assoc]
  rw [← τ.naturality_assoc ψ.τ₁]

/-- **The actual two-step boundary square uses the same original endpoint coefficients.**
For φ,ψ,τ,υ as above and original x, native boundary naturality twice yields
boundaryES(x) followed by the successive first endpoint maps. It equals the
boundaryUH of x followed by the successive third endpoint maps. Their direct
composition law is the actual source/coefficient interchange, not a new model.

Source: derived here.
-/
theorem singleDeltaBoundary_successive_source_coefficient_square
    (φ : S ⟶ T) (ψ : T ⟶ U) (τ : E ⟶ G) (υ : G ⟶ H)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧) :
    singleDeltaBoundary (hS.map_of_exact E) P n m hnm x ≫
        ((singleFunctor D 0).map
          ((E.map φ.τ₁ ≫ τ.app T.X₁) ≫ (G.map ψ.τ₁ ≫ υ.app U.X₁)))⟦m⟧' =
      singleDeltaBoundary (hU.map_of_exact H) P n m hnm
        (x ≫ ((singleFunctor D 0).map
          ((E.map φ.τ₃ ≫ τ.app T.X₃) ≫ (G.map ψ.τ₃ ≫ υ.app U.X₃)))⟦n⟧') := by
  rw [singleDeltaBoundary_endpoint_comp E G H φ ψ τ υ,
    singleDeltaBoundary_first_endpoint_comp E G H φ ψ τ υ]
  exact singleDeltaBoundary_joint_source_coefficient_comp hS hU E G H P n m hnm
    φ ψ τ υ x

/-- **Actual coefficient composition preserves zero original boundary across both source steps.**
For zero-boundary x in S.map E, its direct composite third-endpoint image
has zero boundary in U.map H. The same native composite square reduces that
obstruction to zero, without injectivity, surjectivity or exactness of the source maps.

Source: derived here.
-/
theorem singleDeltaBoundary_composite_source_coefficient_zero
    (φ : S ⟶ T) (ψ : T ⟶ U) (τ : E ⟶ G) (υ : G ⟶ H)
    (x : P ⟶ ((singleFunctor D 0).obj (E.obj S.X₃))⟦n⟧)
    (hx : singleDeltaBoundary (hS.map_of_exact E) P n m hnm x = 0) :
    singleDeltaBoundary (hU.map_of_exact H) P n m hnm
        (x ≫ ((singleFunctor D 0).map
          (E.map (φ.τ₃ ≫ ψ.τ₃) ≫ τ.app U.X₃ ≫ υ.app U.X₃))⟦n⟧') = 0 := by
  rw [← singleDeltaBoundary_joint_source_coefficient_comp hS hU E G H P n m hnm
    φ ψ τ υ x, hx, zero_comp]

end CategoryTheory.ShortComplex
