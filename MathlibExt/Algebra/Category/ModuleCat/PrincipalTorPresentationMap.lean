/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.RegularPrincipalPresentationMorphism

/-!
# The actual principal Tor map of a presentation morphism

The native cokernel map of a square `s*a=b*r` induces a map on the existing
first left-derived balanced tensor functor. For left-regular `a` and `b`,
the original connecting-normalized annihilator readers carry this actual
derived map to `n ↦ r • n`. The proof uses naturality in the original
short-complex presentation and the regular tensor unit comparison.

Identity, composition and coefficient naturality concern the existing
derived functor itself. The kernel square and connecting map record its
relation to the original two-term projective model. A coefficient in an
independent universe uses the existing native module lift.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta

namespace ModuleCat.RegularElement

universe uR v w t

variable (R : Type uR) [Ring R] (N : ModuleCat.{max uR v} R)

/-- Apply the existing first left-derived functor to the actual native quotient map. -/
abbrev principalRightTorPresentationMap (a b r s : R) (h : s * a = b * r) :
    ((rightTensorGroup.{uR, v} R N).leftDerived 1).obj (quotient.{uR, v} R a) ⟶
      ((rightTensorGroup.{uR, v} R N).leftDerived 1).obj (quotient.{uR, v} R b) :=
  ((rightTensorGroup.{uR, v} R N).leftDerived 1).map
    (principalQuotientMap.{uR, v} R a b r s h)

/-- The actual first derived map of the identity principal presentation is the identity. -/
@[simp]
theorem principalRightTorPresentationMap_id (a : R) :
    principalRightTorPresentationMap.{uR, v} R N a a 1 1 (by simp) = 𝟙 _ := by
  change ((rightTensorGroup.{uR, v} R N).leftDerived 1).map
      (principalQuotientMap.{uR, v} R a a 1 1 (by simp)) = _
  rw [principalQuotientMap_id]
  exact ((rightTensorGroup.{uR, v} R N).leftDerived 1).map_id _

/-- Successive actual derived maps retain the order `(t*r,u*s)` of the degree maps. -/
@[reassoc]
theorem principalRightTorPresentationMap_comp (a b c r s t u : R)
    (h : s * a = b * r) (h' : u * b = c * t) :
    principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
        principalRightTorPresentationMap.{uR, v} R N b c t u h' =
      principalRightTorPresentationMap.{uR, v} R N a c (t * r) (u * s)
        (principalPresentation_comp_condition R a b c r s t u h h') := by
  change ((rightTensorGroup.{uR, v} R N).leftDerived 1).map _ ≫
      ((rightTensorGroup.{uR, v} R N).leftDerived 1).map _ =
    ((rightTensorGroup.{uR, v} R N).leftDerived 1).map _
  rw [← Functor.map_comp, principalQuotientMap_comp]

/-- The native derived coefficient transformation commutes with the actual quotient map. -/
@[reassoc]
theorem principalRightTorPresentationMap_coefficient (a b r s : R)
    (h : s * a = b * r) {N' : ModuleCat.{max uR v} R} (g : N ⟶ N') :
    (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
        (quotient.{uR, v} R a) ≫ principalRightTorPresentationMap.{uR, v} R N' a b r s h =
      principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
        (NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).app
          (quotient.{uR, v} R b) :=
  ((NatTrans.leftDerived ((ModuleCat.BalancedTensor.groupBifunctor R).flip.map g) 1).naturality
    (principalQuotientMap.{uR, v} R a b r s h)).symm

/-- The actual degree-one and degree-zero tensor maps restrict to the native cycle kernel. -/
def principalTensorCyclePresentationMap (a b r s : R) (h : s * a = b * r) :
    kernel ((rightTensorGroup.{uR, v} R N).map (leftMultiplication.{uR, v} R a)) ⟶
      kernel ((rightTensorGroup.{uR, v} R N).map (leftMultiplication.{uR, v} R b)) :=
  kernel.map _ _ ((rightTensorGroup.{uR, v} R N).map (leftMultiplication.{uR, v} R r))
    ((rightTensorGroup.{uR, v} R N).map (leftMultiplication.{uR, v} R s))
    (by rw [← Functor.map_comp, principalPresentation_square R a b r s h, Functor.map_comp])

section Regular

local instance principalSequenceFirstProjective (c : R) :
    Projective (sequence.{uR, v} R c).X₁ := by
  change Projective (rightRegular.{uR, v} R)
  infer_instance

local instance principalSequenceMiddleProjective (c : R) :
    Projective (sequence.{uR, v} R c).X₂ := by
  change Projective (rightRegular.{uR, v} R)
  infer_instance

variable (a b r s : R) (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)

include ha hb in
/-- The actual derived map agrees with the cycle map under the native projective-model readers. -/
@[reassoc]
theorem principalRightTorPresentationMap_kernel :
    principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
        (projectivePresentationFirstDerivedKernelIso (rightTensorGroup.{uR, v} R N)
          (sequence.{uR, v} R b) (sequence_shortExact R b hb)).hom =
      (projectivePresentationFirstDerivedKernelIso (rightTensorGroup.{uR, v} R N)
        (sequence.{uR, v} R a) (sequence_shortExact R a ha)).hom ≫
          principalTensorCyclePresentationMap.{uR, v} R N a b r s h := by
  simpa only [principalRightTorPresentationMap, quotient, sequence, ShortComplex.cokernelSequence,
    principalPresentationMorphism_τ₁, principalPresentationMorphism_τ₂,
    principalPresentationMorphism_τ₃, principalTensorCyclePresentationMap] using
    projectivePresentationFirstDerivedKernelIso_naturality (rightTensorGroup.{uR, v} R N)
      (sequence.{uR, v} R a) (sequence_shortExact R a ha)
      (sequence.{uR, v} R b) (sequence_shortExact R b hb)
      (principalPresentationMorphism.{uR, v} R a b r s h)

include ha hb in
/-- Naturality retains the original connecting map into the degree-one tensor term. -/
@[reassoc]
theorem principalRightTorPresentationMap_delta :
    principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
        projectivePresentationDelta (rightTensorGroup.{uR, v} R N)
          (sequence.{uR, v} R b) (sequence_shortExact R b hb) =
      projectivePresentationDelta (rightTensorGroup.{uR, v} R N)
        (sequence.{uR, v} R a) (sequence_shortExact R a ha) ≫
          (rightTensorGroup.{uR, v} R N).map (leftMultiplication.{uR, v} R r) := by
  simpa only [principalRightTorPresentationMap, quotient, sequence, ShortComplex.cokernelSequence,
    principalPresentationMorphism_τ₁, principalPresentationMorphism_τ₃] using
    projectivePresentationDelta_naturality (rightTensorGroup.{uR, v} R N)
      (sequence.{uR, v} R a) (sequence_shortExact R a ha)
      (sequence.{uR, v} R b) (sequence_shortExact R b hb)
      (principalPresentationMorphism.{uR, v} R a b r s h)

/-- The connecting-normalized principal Tor map is multiplication by the degree-one scalar. -/
@[reassoc]
theorem principalRightTorPresentationMap_annihilator :
    principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
        (principalRightTorOneIso.{uR, v} R N b hb).hom =
      (principalRightTorOneIso.{uR, v} R N a ha).hom ≫
        principalAnnihilatorPresentationMap R N a b r s h := by
  let F : ModuleCat.{max uR v} Rᵐᵒᵖ ⥤ AddCommGrpCat.{max uR v} :=
    rightTensorGroup.{uR, v} R N
  let Sa := sequence.{uR, v} R a
  let Sb := sequence.{uR, v} R b
  let hSa := sequence_shortExact.{uR, v} R a ha
  let hSb := sequence_shortExact.{uR, v} R b hb
  let U := regularRightTensorUnitIso.{uR, v} R N
  have hd : principalRightTorPresentationMap.{uR, v} R N a b r s h ≫
      projectivePresentationDelta F Sb hSb =
      projectivePresentationDelta F Sa hSa ≫ F.map (leftMultiplication.{uR, v} R r) :=
    principalRightTorPresentationMap_delta.{uR, v} R N a b r s h ha hb
  have hu : F.map (leftMultiplication.{uR, v} R r) ≫ U.hom =
      U.hom ≫ AddCommGrpCat.ofHom (coefficientAction R r N) :=
    regularRightTensorUnitIso_leftMultiplication.{uR, v} R N r
  let φ := principalPresentationMorphism.{uR, v} R a b r s h
  have hδ : (F.leftDerived 1).map φ.τ₃ ≫ projectivePresentationDelta F Sb hSb =
      projectivePresentationDelta F Sa hSa ≫ F.map φ.τ₁ :=
    projectivePresentationDelta_naturality F Sa hSa Sb hSb φ
  have hunit : F.map φ.τ₁ ≫ U.hom =
      U.hom ≫ AddCommGrpCat.ofHom (coefficientAction R r N) := by
    simpa only [φ, principalPresentationMorphism_τ₁, Sa, Sb, sequence,
      ShortComplex.cokernelSequence] using hu
  have hmodel : (F.leftDerived 1).map φ.τ₃ ≫
        (projectivePresentationDelta F Sb hSb ≫ U.hom) =
      (projectivePresentationDelta F Sa hSa ≫ U.hom) ≫
        AddCommGrpCat.ofHom (coefficientAction R r N) := by
    calc
      _ = ((F.leftDerived 1).map φ.τ₃ ≫ projectivePresentationDelta F Sb hSb) ≫
          U.hom := (Category.assoc _ _ _).symm
      _ = (projectivePresentationDelta F Sa hSa ≫ F.map φ.τ₁) ≫ U.hom :=
        congrArg (fun m : (F.leftDerived 1).obj Sa.X₃ ⟶ F.obj Sb.X₁ => m ≫ U.hom) hδ
      _ = projectivePresentationDelta F Sa hSa ≫ (F.map φ.τ₁ ≫ U.hom) :=
        Category.assoc _ _ _
      _ = projectivePresentationDelta F Sa hSa ≫
          (U.hom ≫ AddCommGrpCat.ofHom (coefficientAction R r N)) :=
        congrArg (fun m : F.obj Sa.X₁ ⟶ coefficientGroup R N =>
          projectivePresentationDelta F Sa hSa ≫ m) hunit
      _ = _ := (Category.assoc _ _ _).symm
  apply (cancel_mono (annihilatorInclusion R N b)).1
  simpa only [Category.assoc, principalRightTorPresentationMap, quotient, sequence,
    ShortComplex.cokernelSequence, φ, principalPresentationMorphism_τ₃,
    principalRightTorOneIso_hom_inclusion.{uR, v} R N a ha,
    principalRightTorOneIso_hom_inclusion_assoc.{uR, v} R N a ha,
    principalRightTorOneIso_hom_inclusion.{uR, v} R N b hb,
    principalAnnihilatorPresentationMap_inclusion R N a b r s h,
    projectivePresentationDelta, F, Sa, Sb, hSa, hSb, U] using! hmodel

/-- Every original coefficient reader transforms by the degree-one scalar `r`. -/
theorem principalRightTorPresentationMap_read
    (x : ((rightTensorGroup.{uR, v} R N).leftDerived 1).obj (quotient.{uR, v} R a)) :
    ((principalRightTorOneIso.{uR, v} R N b hb).hom.hom
      (principalRightTorPresentationMap.{uR, v} R N a b r s h x)).val =
      r • ((principalRightTorOneIso.{uR, v} R N a ha).hom.hom x).val := by
  have hx := ConcreteCategory.congr_hom
    (principalRightTorPresentationMap_annihilator.{uR, v} R N a b r s h ha hb) x
  exact congrArg Subtype.val hx

/-- An actual annihilated coefficient maps to the canonical class of `r • n`. -/
theorem principalRightTorPresentationMap_class (n : N) (hn : a • n = 0) :
    principalRightTorPresentationMap.{uR, v} R N a b r s h
        (principalRightTorOneClass.{uR, v} R N a ha n hn) =
      principalRightTorOneClass.{uR, v} R N b hb (r • n)
        (principalPresentation_smul_zero R N a b r s h n hn) := by
  apply (AddCommGrpCat.mono_iff_injective (principalRightTorOneIso.{uR, v} R N b hb).hom).1
    (by infer_instance)
  rw [principalRightTorOneClass_read.{uR, v} R N b hb (r • n)
    (principalPresentation_smul_zero R N a b r s h n hn)]
  apply Subtype.ext
  change ((principalRightTorOneIso.{uR, v} R N b hb).hom.hom
      (principalRightTorPresentationMap.{uR, v} R N a b r s h
        (principalRightTorOneClass.{uR, v} R N a ha n hn))).val = r • n
  rw [principalRightTorPresentationMap_read.{uR, v} R N a b r s h ha hb,
    principalRightTorOneClass_read.{uR, v} R N a ha n hn]

end Regular

/-- An original coefficient module keeps its own universe before the native common lift. -/
abbrev principalRightTorPresentationMapAt (a b r s : R) (h : s * a = b * r)
    (M : ModuleCat.{w} R) :
    let L := ModuleCat.uliftFunctor.{max uR w t, w} R
    ((rightTensorGroup.{uR, max w t} R (L.obj M)).leftDerived 1).obj
        (quotient.{uR, max w t} R a) ⟶
      ((rightTensorGroup.{uR, max w t} R (L.obj M)).leftDerived 1).obj
        (quotient.{uR, max w t} R b) :=
  principalRightTorPresentationMap.{uR, max w t} R
    ((ModuleCat.uliftFunctor.{max uR w t, w} R).obj M) a b r s h

/-- The native common lift retains the same connecting-normalized annihilator square. -/
@[reassoc]
theorem principalRightTorPresentationMapAt_annihilator (a b r s : R)
    (h : s * a = b * r) (ha : IsLeftRegular a) (hb : IsLeftRegular b)
    (M : ModuleCat.{w} R) :
    let L := ModuleCat.uliftFunctor.{max uR w t, w} R
    principalRightTorPresentationMapAt.{uR, w, t} R a b r s h M ≫
        (principalRightTorOneIsoAt.{uR, w, t} R b hb M).hom =
      (principalRightTorOneIsoAt.{uR, w, t} R a ha M).hom ≫
        principalAnnihilatorPresentationMap R (L.obj M) a b r s h :=
  principalRightTorPresentationMap_annihilator.{uR, max w t} R
    ((ModuleCat.uliftFunctor.{max uR w t, w} R).obj M) a b r s h ha hb

/-- The native right-tensor additive dictionary at an explicit raw coefficient universe. -/
local instance principalRawRightTensorAdditive (M : ModuleCat.{v} R) :
    ((ModuleCat.BalancedTensor.groupBifunctor.{uR, v} R).flip.obj M).Additive where
  map_add {_P _P'} f g :=
    NatTrans.congr_app ((ModuleCat.BalancedTensor.groupBifunctor.{uR, v} R).map_add
      (f := f) (g := g)) M

/-- Coefficient maps lifted from the original universe commute with the actual presentation map. -/
@[reassoc]
theorem principalRightTorPresentationMapAt_coefficient (a b r s : R)
    (h : s * a = b * r) {M M' : ModuleCat.{w} R} (g : M ⟶ M') :
    let L := ModuleCat.uliftFunctor.{max uR w t, w} R
    (NatTrans.leftDerived
      ((ModuleCat.BalancedTensor.groupBifunctor.{uR, max uR w t} R).flip.map (L.map g) :
        rightTensorGroup.{uR, max w t} R (L.obj M) ⟶
          rightTensorGroup.{uR, max w t} R (L.obj M')) 1).app
        (quotient.{uR, max w t} R a) ≫
      principalRightTorPresentationMapAt.{uR, w, t} R a b r s h M' =
    principalRightTorPresentationMapAt.{uR, w, t} R a b r s h M ≫
      (NatTrans.leftDerived
      ((ModuleCat.BalancedTensor.groupBifunctor.{uR, max uR w t} R).flip.map (L.map g) :
        rightTensorGroup.{uR, max w t} R (L.obj M) ⟶
          rightTensorGroup.{uR, max w t} R (L.obj M')) 1).app
        (quotient.{uR, max w t} R b) :=
  principalRightTorPresentationMap_coefficient.{uR, max w t} R
    ((ModuleCat.uliftFunctor.{max uR w t, w} R).obj M) a b r s h
      ((ModuleCat.uliftFunctor.{max uR w t, w} R).map g)

end ModuleCat.RegularElement
