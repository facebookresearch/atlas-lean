/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteLength
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Finite products and biproducts of finite-length modules

Over any ring, finite-length modules are stable under binary products. The native
ObjectProperty closure machinery then provides finite products in the same full subcategory,
and native preadditive constructions provide finite biproducts and coproducts.

The native inclusion preserves these operations. All module carrier universes remain
independent of the ring universe; no Noetherian-ring, field or coefficient-flatness
condition is added. Only finite families are covered.
-/

public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace ModuleCat

variable (R : Type u) [Ring R]

instance finiteLengthProperty_closedUnderBinaryProducts :
    (finiteLengthProperty.{u, v} R).IsClosedUnderBinaryProducts := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F, hF⟩
  let X := F.obj (Discrete.mk WalkingPair.left)
  let Y := F.obj (Discrete.mk WalkingPair.right)
  have hX : IsFiniteLength R X := hF (Discrete.mk WalkingPair.left)
  have hY : IsFiniteLength R Y := hF (Discrete.mk WalkingPair.right)
  have hp : IsFiniteLength R (ModuleCat.of R (X × Y)) := by
    change IsFiniteLength R (X × Y)
    letI : IsNoetherian R X := (isFiniteLength_iff_isNoetherian_isArtinian.mp hX).1
    letI : IsArtinian R X := (isFiniteLength_iff_isNoetherian_isArtinian.mp hX).2
    letI : IsNoetherian R Y := (isFiniteLength_iff_isNoetherian_isArtinian.mp hY).1
    letI : IsArtinian R Y := (isFiniteLength_iff_isNoetherian_isArtinian.mp hY).2
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  let e : limit F ≅ ModuleCat.of R (X × Y) :=
    HasLimit.isoOfNatIso (diagramIsoPair F) ≪≫
      IsLimit.conePointUniqueUpToIso (limit.isLimit (pair X Y))
        (binaryProductLimitCone X Y).isLimit
  exact hp.of_surjective (f := e.inv.hom)
    ((ModuleCat.epi_iff_surjective e.inv).mp inferInstance)

instance finiteLengthProperty_closedUnderFiniteProducts :
    (finiteLengthProperty.{u, v} R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

instance finiteLength_hasFiniteBiproducts : HasFiniteBiproducts (FiniteLength.{u, v} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance finiteLengthProperty_closedUnderFiniteCoproducts :
    (finiteLengthProperty.{u, v} R).IsClosedUnderFiniteCoproducts where
  isClosedUnderColimitsOfShape J _ :=
    (finiteLengthProperty.{u, v} R).isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι
      (Discrete J)

instance finiteLengthInclusion_preservesBinaryBiproducts :
    PreservesBinaryBiproducts (finiteLengthProperty.{u, v} R).ι :=
  preservesBinaryBiproducts_of_preservesBiproducts _

end ModuleCat
