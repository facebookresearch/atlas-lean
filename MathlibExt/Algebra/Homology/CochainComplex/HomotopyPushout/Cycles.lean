/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CochainComplex.HomotopyPushout.MayerVietoris

/-!
# Cycle representatives of the Mayer–Vietoris boundary

The boundary is computed by the actual cone triangle and the native shift
isomorphism on short complexes. This gives a short-complex morphism from the
three terms around degree n of the homotopy pushout to the three terms around
degree n+1 of its source. Its middle component is the negative source
projection. Homology classes are transported through this morphism, so the
formula applies to genuine classes rather than merely chain elements.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.HomComplex

universe u v

namespace CochainComplex.HomotopyPushout

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y Z : CochainComplex C ℤ} (f : X ⟶ Y) (g : X ⟶ Z)

/-- The short-complex map of the actual triangle boundary, followed by the
native degree-one shift identification. -/
def boundaryShortComplexMap (n : ℤ) : (obj f g).sc n ⟶ X.sc (n + 1) :=
  (HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map
      (triangle f g).mor₃ ≫
    (CochainComplex.shiftShortComplexFunctorIso C 1 n (n + 1) (by omega)).hom.app X

/-- The literal Mayer–Vietoris boundary is the homology map of the native
short-complex boundary coordinates. -/
theorem boundary_eq_shortComplex_homologyMap (n : ℤ) :
    boundary f g n = ShortComplex.homologyMap (boundaryShortComplexMap f g n) := by
  unfold boundary
  simp only [Functor.shiftMap, Functor.shiftIso, Functor.ShiftSequence.shiftIso,
    CochainComplex.ShiftSequence.shiftIso_hom_app]
  rw [← ShortComplex.homologyMap_comp]
  rfl

/-- The middle component of the boundary is negative the source projection
from the cone. -/
theorem boundaryShortComplexMap_τ₂ (n : ℤ) :
    (boundaryShortComplexMap f g n).τ₂ =
      -(mappingCone.fst (signedSpanMap f g)).1.v n (n + 1) rfl := by
  change (triangle f g).mor₃.f n ≫
      (X.shiftFunctorObjXIso 1 n (n + 1) (by omega)).hom = _
  apply mappingCone.ext_from (signedSpanMap f g) (n + 1) n rfl
  · rw [← Category.assoc, source_component_boundary]
    simp [Preadditive.neg_comp, Preadditive.comp_neg,
      mappingCone.inl_v_fst_v]
  · rw [← Category.assoc, target_component_boundary]
    simp

/-- The boundary on an arbitrary morphism into the cycle object is the map
of cycles followed by the source homology quotient. -/
@[reassoc]
theorem cycles_boundary {A : C} (n : ℤ) (a : A ⟶ (obj f g).cycles n) :
    a ≫ (obj f g).homologyπ n ≫ boundary f g n =
      a ≫ ShortComplex.cyclesMap (boundaryShortComplexMap f g n) ≫
        X.homologyπ (n + 1) := by
  rw [boundary_eq_shortComplex_homologyMap, ShortComplex.homologyπ_naturality]

/-- Cycle-coordinate transport is detected by the inclusion into the middle term. -/
@[reassoc]
theorem cycles_boundary_middle (n : ℤ) :
    ShortComplex.cyclesMap (boundaryShortComplexMap f g n) ≫ X.iCycles (n + 1) =
      (obj f g).iCycles n ≫
        -(mappingCone.fst (signedSpanMap f g)).1.v n (n + 1) rfl := by
  rw [ShortComplex.cyclesMap_i, boundaryShortComplexMap_τ₂]

end CochainComplex.HomotopyPushout

