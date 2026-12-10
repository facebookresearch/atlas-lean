/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerPushoutNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackBaer

/-!
# Algebra-pullback naturality of actual Baer maps

The existing compatible-pair quotient map from the Baer representative of the
two pullbacks to the pullback of the Baer representative is an actual framed
isomorphism. Its literal value retains the old fiber quotient and the new
common base coordinate.

This map is natural in both actual relative maps and actual framed maps. Its
derivation coordinates commute with native algebra precomposition into the
exact restricted coefficient modules. The algebra map is arbitrary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The actual old fiber of a pair of compatible-pair pullback elements. -/
def basePullbackBaerFiber (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S) :
    (e₁.basePullback a).baerFiber (e₂.basePullback a) →ₐ[k] e₁.baerFiber e₂ :=
  BaseHom.baerFiberMap (e₁.basePullbackToOriginal a) (e₂.basePullbackToOriginal a)

/-- The old fiber retains the literal original extending-algebra coordinates. -/
@[simp]
theorem basePullbackBaerFiber_val (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S)
    (x : (e₁.basePullback a).baerFiber (e₂.basePullback a)) :
    (basePullbackBaerFiber e₁ e₂ a x).val = (x.val.1.val.1, x.val.2.val.1) := rfl

/-- The actual base-pullback Baer map retains its old quotient and new base coordinate. -/
@[simp]
theorem basePullbackBaerHom_mk_val (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S)
    (x : (e₁.basePullback a).baerFiber (e₂.basePullback a)) :
    ((basePullbackBaerHom e₁ e₂ a).hom.hom
        (baerQuotientMk (e₁.basePullback a) (e₂.basePullback a) x)).val =
      (baerQuotientMk e₁ e₂ (basePullbackBaerFiber e₁ e₂ a x), x.val.1.val.2) := by
  rw [basePullbackBaerHom, basePullbackFactor_val]
  apply Prod.ext
  · exact BaseHom.baerQuotientMap_mk (e₁.basePullbackToOriginal a)
      (e₂.basePullbackToOriginal a) x
  · rfl

/-- The existing actual comparison earns its native framed isomorphism. -/
def baerPullbackIso (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S) :
    (e₁.basePullback a).baerSumRep (e₂.basePullback a) ≅ (e₁.baerSumRep e₂).basePullback a :=
  asIso (basePullbackBaerHom e₁ e₂ a)

/-- The native isomorphism retains the actual compatible-pair quotient hom. -/
@[simp]
theorem baerPullbackIso_hom (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S) :
    (baerPullbackIso e₁ e₂ a).hom = basePullbackBaerHom e₁ e₂ a := rfl

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M} {f₁ f₂ : FramedSquareZeroExtension S N}

/-- The actual pullback Baer comparison is natural in both relative algebra maps. -/
theorem baerPullback_naturality (a : S' ⟶ S)
    (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂) :
    ((basePullbackMapRelative a h₁).baerSumRep (basePullbackMapRelative a h₂)).comp
        (ofHom (basePullbackBaerHom f₁ f₂ a)) =
      (ofHom (basePullbackBaerHom e₁ e₂ a)).comp
        (basePullbackMapRelative a (h₁.baerSumRep h₂)) := by
  apply baerSumRep_hom_ext
  intro x
  apply Subtype.ext
  change ((basePullbackBaerHom f₁ f₂ a).hom.hom
      (((basePullbackMapRelative a h₁).baerSumRep (basePullbackMapRelative a h₂)).hom.hom
        (baerQuotientMk (e₁.basePullback a) (e₂.basePullback a) x))).val =
    ((basePullbackMapRelative a (h₁.baerSumRep h₂)).hom.hom
      ((basePullbackBaerHom e₁ e₂ a).hom.hom
        (baerQuotientMk (e₁.basePullback a) (e₂.basePullback a) x))).val
  rw [baerSumRep_apply_mk, basePullbackBaerHom_mk_val,
    basePullbackMapRelative_val, basePullbackBaerHom_mk_val, baerSumRep_apply_mk]
  apply Prod.ext
  · apply congrArg (baerQuotientMk f₁ f₂)
    apply Subtype.ext
    rfl
  · rfl

/-- Native relative vector differences of pulled-back Baer maps retain precomposition of their sum. -/
theorem baerPullback_derivation_vsub (a : S' ⟶ S)
    (h₁ i₁ : RelativeHom φ e₁ f₁) (h₂ i₂ : RelativeHom φ e₂ f₂) :
    ((basePullbackMapRelative a h₁).baerSumRep (basePullbackMapRelative a h₂) -ᵥ
      (basePullbackMapRelative a i₁).baerSumRep (basePullbackMapRelative a i₂) :
        Derivation k ↥S' ((ModuleCat.restrictScalars a.hom.toRingHom).obj N).carrier) =
      basePullbackDerivation a ((h₁ -ᵥ i₁ : Derivation k ↥S N.carrier) + (h₂ -ᵥ i₂)) := by
  rw [baerSumRep_derivation_vsub, derivation_vsub_basePullback,
    derivation_vsub_basePullback, (basePullbackDerivation a).map_add]

/-- Actual pulled-back relative Baer reference coordinates are the native precomposition of their sum. -/
theorem derivationEquivOf_baerPullback (a : S' ⟶ S)
    (i₁ h₁ : RelativeHom φ e₁ f₁) (i₂ h₂ : RelativeHom φ e₂ f₂) :
    derivationEquivOf
        ((basePullbackMapRelative a i₁).baerSumRep (basePullbackMapRelative a i₂))
        ((basePullbackMapRelative a h₁).baerSumRep (basePullbackMapRelative a h₂)) =
      basePullbackDerivation a (derivationEquivOf i₁ h₁ + derivationEquivOf i₂ h₂) :=
  baerPullback_derivation_vsub a h₁ i₁ h₂ i₂

end RelativeHom

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}

/-- The actual compatible-pair Baer comparison is natural in both framed algebra maps. -/
theorem baerPullback_naturality (a : S' ⟶ S) (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    baerSumMap ((basePullbackFunctor a).map h₁) ((basePullbackFunctor a).map h₂) ≫
        basePullbackBaerHom f₁ f₂ a =
      basePullbackBaerHom e₁ e₂ a ≫ (basePullbackFunctor a).map (baerSumMap h₁ h₂) := by
  apply Hom.ext
  exact congrArg RelativeHom.hom
    (RelativeHom.baerPullback_naturality a (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂))

/-- The actual pullback comparison commutes with the two native derivation automorphisms. -/
theorem baerPullback_derivation_naturality (e₁ e₂ : FramedSquareZeroExtension S M)
    (a : S' ⟶ S) (d₁ d₂ : Derivation k ↥S M.carrier) :
    baerSumMap (ofDerivation (e₁.basePullback a) (basePullbackDerivation a d₁))
        (ofDerivation (e₂.basePullback a) (basePullbackDerivation a d₂)) ≫
        basePullbackBaerHom e₁ e₂ a =
      basePullbackBaerHom e₁ e₂ a ≫
        ofDerivation ((e₁.baerSumRep e₂).basePullback a) (basePullbackDerivation a (d₁ + d₂)) := by
  rw [baerSumMap_ofDerivation, ← (basePullbackDerivation a).map_add]
  exact derivation_naturality (basePullbackBaerHom e₁ e₂ a) _

/-- Native framed Baer-map differences retain the precomposition of the two original differences. -/
theorem baerPullback_derivation_vsub (a : S' ⟶ S) (h₁ i₁ : e₁ ⟶ f₁) (h₂ i₂ : e₂ ⟶ f₂) :
    (baerSumMap ((basePullbackFunctor a).map h₁) ((basePullbackFunctor a).map h₂) -ᵥ
      baerSumMap ((basePullbackFunctor a).map i₁) ((basePullbackFunctor a).map i₂) :
        Derivation k ↥S' ((ModuleCat.restrictScalars a.hom.toRingHom).obj M).carrier) =
      basePullbackDerivation a ((h₁ -ᵥ i₁ : Derivation k ↥S M.carrier) + (h₂ -ᵥ i₂)) := by
  rw [baerSumMap_derivation_vsub, derivation_vsub_basePullback,
    derivation_vsub_basePullback, (basePullbackDerivation a).map_add]

end Hom

/-- The actual base-pullback comparison is a native natural isomorphism of Baer bifunctors. -/
def baerPullbackFunctorIso (a : S' ⟶ S) :
    (basePullbackFunctor a).prod (basePullbackFunctor a) ⋙
        baerSumFunctor (S := S') (M := (ModuleCat.restrictScalars a.hom.toRingHom).obj M) ≅
      baerSumFunctor (S := S) (M := M) ⋙ basePullbackFunctor a :=
  NatIso.ofComponents (fun e => baerPullbackIso e.1 e.2 a)
    (by
      intro e f h
      exact Hom.baerPullback_naturality a h.1 h.2)

end CommAlgCat.FramedSquareZeroExtension
