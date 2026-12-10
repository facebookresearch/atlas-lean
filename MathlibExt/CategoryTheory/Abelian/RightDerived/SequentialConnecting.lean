/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Connecting morphisms for short exact inverse towers

The native snake lemma is applied to the original product differences.
Its kernel row consists of the chosen inverse limits; its cokernel row
consists of the actual first right-derived limits, using their proved
cokernel universal properties. The connecting map is natural for maps
of short exact systems. Its image is the cokernel of the preceding
limit map and the kernel of the following derived-limit map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Limits.SequentialConnecting

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

abbrev rightDerivedOne : (ℕᵒᵖ ⥤ C) ⥤ C :=
  (lim (J := ℕᵒᵖ) (C := C)).rightDerived 1

def productFunctor : (ℕᵒᵖ ⥤ C) ⥤ C where
  obj := sequentialProduct
  map := sequentialProductMap
  map_id := sequentialProductMap_id
  map_comp f g := (sequentialProductMap_comp f g).symm

def discreteIndex : Discrete ℕ ⥤ ℕᵒᵖ := Discrete.functor op

abbrev restrictToObjects : (ℕᵒᵖ ⥤ C) ⥤ (Discrete ℕ ⥤ C) :=
  (whiskeringLeft (Discrete ℕ) ℕᵒᵖ C).obj discreteIndex

def productDiagramIso (A : ℕᵒᵖ ⥤ C) :
    discreteIndex ⋙ A ≅ Discrete.functor (fun n : ℕ => A.obj (op n)) :=
  Discrete.natIso (fun _ => Iso.refl _)

def productComparisonIso (A : ℕᵒᵖ ⥤ C) :
    limit (discreteIndex ⋙ A) ≅ sequentialProduct A :=
  HasLimit.isoOfNatIso (productDiagramIso A)

@[reassoc, simp]
theorem productComparisonIso_projection (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (productComparisonIso A).hom ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      limit.π (discreteIndex ⋙ A) (Discrete.mk n) := by
  simpa [productComparisonIso, productDiagramIso] using
    HasLimit.isoOfNatIso_hom_π (productDiagramIso A) (Discrete.mk n)

def productFunctorIso : restrictToObjects (C := C) ⋙
    lim (J := Discrete ℕ) (C := C) ≅ productFunctor :=
  NatIso.ofComponents productComparisonIso (by
    intro A B f
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, productComparisonIso_projection, Category.assoc,
      sequentialProductMap_π, ← Category.assoc, productComparisonIso_projection]
    change limMap (whiskerLeft discreteIndex f) ≫
        limit.π (discreteIndex ⋙ B) (Discrete.mk n) =
      limit.π (discreteIndex ⋙ A) (Discrete.mk n) ≫ f.app (op n)
    simp)

instance productFunctor_additive : (productFunctor (C := C)).Additive :=
  Functor.additive_of_iso productFunctorIso

instance productFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (productFunctor (C := C)) :=
  preservesFiniteLimits_of_natIso productFunctorIso

instance productFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (productFunctor (C := C)) := by
  letI : PreservesFiniteColimits (lim (J := Discrete ℕ) (C := C)) := inferInstance
  exact preservesFiniteColimits_of_natIso productFunctorIso

/-- Degreewise short exactness gives the native short exact system in
the functor category. Homology and mono/epi laws are evaluated pointwise. -/
theorem shortExact_of_degreewise (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : ∀ n : ℕ, (S.map ((evaluation ℕᵒᵖ C).obj (op n))).ShortExact) :
    S.ShortExact where
  exact := by
    rw [S.exact_iff_isZero_homology]
    apply Functor.isZero
    intro n
    let F := (evaluation ℕᵒᵖ C).obj n
    have h₀ : IsZero (S.map F).homology :=
      (S.map F).exact_iff_isZero_homology.mp (h n.unop).exact
    exact (Iso.isZero_iff (S.mapHomologyIso F)).mp h₀
  mono_f := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    exact (h n.unop).mono_f
  epi_g := by
    rw [NatTrans.epi_iff_epi_app]
    intro n
    exact (h n.unop).epi_g

def productRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C := S.map productFunctor

def limitRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C :=
  S.map (lim (J := ℕᵒᵖ) (C := C))

def derivedRow (S : ShortComplex (ℕᵒᵖ ⥤ C)) : ShortComplex C := S.map rightDerivedOne

theorem productRow_shortExact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (productRow S).ShortExact :=
  hS.map_of_exact productFunctor

def differenceMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) : productRow S ⟶ productRow S where
  τ₁ := sequentialDifference S.X₁
  τ₂ := sequentialDifference S.X₂
  τ₃ := sequentialDifference S.X₃
  comm₁₂ := (sequentialDifference_naturality S.f).symm
  comm₂₃ := (sequentialDifference_naturality S.g).symm

def limitInclusion (S : ShortComplex (ℕᵒᵖ ⥤ C)) : limitRow S ⟶ productRow S where
  τ₁ := sequentialLimitToProduct S.X₁
  τ₂ := sequentialLimitToProduct S.X₂
  τ₃ := sequentialLimitToProduct S.X₃
  comm₁₂ := sequentialLimitToProduct_naturality S.f
  comm₂₃ := sequentialLimitToProduct_naturality S.g

def derivedProjection (S : ShortComplex (ℕᵒᵖ ⥤ C)) : productRow S ⟶ derivedRow S where
  τ₁ := sequentialRightDerivedOneπ S.X₁
  τ₂ := sequentialRightDerivedOneπ S.X₂
  τ₃ := sequentialRightDerivedOneπ S.X₃
  comm₁₂ := (sequentialRightDerivedOneπ_naturality S.f).symm
  comm₂₃ := (sequentialRightDerivedOneπ_naturality S.g).symm

theorem limitInclusion_differenceMap (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    limitInclusion S ≫ differenceMap S = 0 := by
  ext
  · exact sequentialLimitToProduct_comp_difference S.X₁
  · exact sequentialLimitToProduct_comp_difference S.X₂
  · exact sequentialLimitToProduct_comp_difference S.X₃

theorem differenceMap_derivedProjection (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    differenceMap S ≫ derivedProjection S = 0 := by
  ext
  · exact sequentialDifference_rightDerivedOneπ_zero S.X₁
  · exact sequentialDifference_rightDerivedOneπ_zero S.X₂
  · exact sequentialDifference_rightDerivedOneπ_zero S.X₃

def limitInclusion_isKernel (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    IsLimit (KernelFork.ofι (limitInclusion S) (limitInclusion_differenceMap S)) := by
  apply ShortComplex.isLimitOfIsLimitπ
  · exact (isLimitMapConeForkEquiv' ShortComplex.π₁
      (limitInclusion_differenceMap S)).symm
        (sequentialLimitShortComplex_exact S.X₁).fIsKernel
  · exact (isLimitMapConeForkEquiv' ShortComplex.π₂
      (limitInclusion_differenceMap S)).symm
        (sequentialLimitShortComplex_exact S.X₂).fIsKernel
  · exact (isLimitMapConeForkEquiv' ShortComplex.π₃
      (limitInclusion_differenceMap S)).symm
        (sequentialLimitShortComplex_exact S.X₃).fIsKernel

def derivedProjection_isCokernel (S : ShortComplex (ℕᵒᵖ ⥤ C)) :
    IsColimit (CokernelCofork.ofπ (derivedProjection S)
      (differenceMap_derivedProjection S)) := by
  apply ShortComplex.isColimitOfIsColimitπ
  · exact (isColimitMapCoconeCoforkEquiv' ShortComplex.π₁
      (differenceMap_derivedProjection S)).symm (sequentialRightDerivedOneπ_isCokernel S.X₁)
  · exact (isColimitMapCoconeCoforkEquiv' ShortComplex.π₂
      (differenceMap_derivedProjection S)).symm (sequentialRightDerivedOneπ_isCokernel S.X₂)
  · exact (isColimitMapCoconeCoforkEquiv' ShortComplex.π₃
      (differenceMap_derivedProjection S)).symm (sequentialRightDerivedOneπ_isCokernel S.X₃)

def snakeInput (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    ShortComplex.SnakeInput C where
  L₀ := limitRow S
  L₁ := productRow S
  L₂ := productRow S
  L₃ := derivedRow S
  v₀₁ := limitInclusion S
  v₁₂ := differenceMap S
  v₂₃ := derivedProjection S
  w₀₂ := limitInclusion_differenceMap S
  w₁₃ := differenceMap_derivedProjection S
  h₀ := limitInclusion_isKernel S
  h₃ := derivedProjection_isCokernel S
  L₁_exact := (productRow_shortExact S hS).exact
  epi_L₁_g := (productRow_shortExact S hS).epi_g
  L₂_exact := (productRow_shortExact S hS).exact
  mono_L₂_f := (productRow_shortExact S hS).mono_f

def connecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    limit S.X₃ ⟶ rightDerivedOne.obj S.X₁ := (snakeInput S hS).δ

theorem limitMap_connecting_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    limMap S.g ≫ connecting S hS = 0 := (snakeInput S hS).L₀_g_δ

theorem connecting_rightDerivedMap_zero (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) : connecting S hS ≫ rightDerivedOne.map S.f = 0 :=
  (snakeInput S hS).δ_L₃_f

def beforeConnecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) : ShortComplex C :=
  ShortComplex.mk (limMap S.g) (connecting S hS) (limitMap_connecting_zero S hS)

def afterConnecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) : ShortComplex C :=
  ShortComplex.mk (connecting S hS) (rightDerivedOne.map S.f)
    (connecting_rightDerivedMap_zero S hS)

theorem beforeConnecting_exact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (beforeConnecting S hS).Exact := (snakeInput S hS).L₁'_exact

theorem afterConnecting_exact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (afterConnecting S hS).Exact := (snakeInput S hS).L₂'_exact

theorem derivedRow_exact (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    (derivedRow S).Exact := (snakeInput S hS).L₃_exact

theorem rightDerivedMap_epi (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    Epi (rightDerivedOne.map S.g) := by
  letI : Epi (productRow S).g := (productRow_shortExact S hS).epi_g
  change Epi (snakeInput S hS).L₃.g
  infer_instance

def snakeMap {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) : snakeInput S hS ⟶ snakeInput T hT where
  f₀ := (lim (J := ℕᵒᵖ) (C := C)).mapShortComplex.map φ
  f₁ := (productFunctor (C := C)).mapShortComplex.map φ
  f₂ := (productFunctor (C := C)).mapShortComplex.map φ
  f₃ := (rightDerivedOne (C := C)).mapShortComplex.map φ
  comm₀₁ := by
    ext
    · exact (sequentialLimitToProduct_naturality φ.τ₁).symm
    · exact (sequentialLimitToProduct_naturality φ.τ₂).symm
    · exact (sequentialLimitToProduct_naturality φ.τ₃).symm
  comm₁₂ := by
    ext
    · exact sequentialDifference_naturality φ.τ₁
    · exact sequentialDifference_naturality φ.τ₂
    · exact sequentialDifference_naturality φ.τ₃
  comm₂₃ := by
    ext
    · exact sequentialRightDerivedOneπ_naturality φ.τ₁
    · exact sequentialRightDerivedOneπ_naturality φ.τ₂
    · exact sequentialRightDerivedOneπ_naturality φ.τ₃

@[reassoc]
theorem connecting_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)} (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) :
    connecting S hS ≫ rightDerivedOne.map φ.τ₁ = limMap φ.τ₃ ≫ connecting T hT :=
  ShortComplex.SnakeInput.naturality_δ (snakeMap φ hS hT)

/-- The native connecting map is computed by actual product lifts and
the original first-derived quotient, with no selected output isomorphism. -/
theorem connecting_eq_of_product_lifts (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) {X : C} (x₃ : X ⟶ limit S.X₃)
    (x₂ : X ⟶ sequentialProduct S.X₂) (x₁ : X ⟶ sequentialProduct S.X₁)
    (h₂ : x₂ ≫ sequentialProductMap S.g = x₃ ≫ sequentialLimitToProduct S.X₃)
    (h₁ : x₁ ≫ sequentialProductMap S.f = x₂ ≫ sequentialDifference S.X₂) :
    x₃ ≫ connecting S hS = x₁ ≫ sequentialRightDerivedOneπ S.X₁ :=
  (snakeInput S hS).δ_eq x₃ x₂ x₁ h₂ h₁

def connectingCokernelIsoImage (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    cokernel (limMap S.g) ≅ Abelian.image (connecting S hS) := by
  let A := beforeConnecting S hS
  letI : Mono A.cokernelToAbelianCoimage :=
    (A.exact_iff_exact_coimage_π.mp (beforeConnecting_exact S hS)).mono_cokernelDesc
  exact asIso A.cokernelToAbelianCoimage ≪≫ Abelian.coimageIsoImage A.g

@[reassoc]
theorem connectingCokernelIsoImage_projection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) :
    cokernel.π (limMap S.g) ≫ (connectingCokernelIsoImage S hS).hom ≫
      Abelian.image.ι (connecting S hS) = connecting S hS := by
  dsimp only [connectingCokernelIsoImage, Iso.trans_hom]
  simp only [asIso_hom, Category.assoc,
    ShortComplex.cokernel_π_comp_cokernelToAbelianCoimage_assoc,
    Abelian.coimageIsoImage]
  exact Abelian.coimage_image_factorisation _

def connectingCokernelIsoKernel (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    cokernel (limMap S.g) ≅ kernel (rightDerivedOne.map S.f) := by
  let A := afterConnecting S hS
  letI : IsIso (imageToKernel' A.f A.g A.zero) :=
    (afterConnecting_exact S hS).isIso_imageToKernel'
  exact connectingCokernelIsoImage S hS ≪≫ Abelian.imageIsoImage A.f ≪≫
    asIso (imageToKernel' A.f A.g A.zero)

@[reassoc]
theorem connectingCokernelIsoKernel_projection (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (hS : S.ShortExact) :
    cokernel.π (limMap S.g) ≫ (connectingCokernelIsoKernel S hS).hom ≫
      kernel.ι (rightDerivedOne.map S.f) = connecting S hS := by
  dsimp only [connectingCokernelIsoKernel, Iso.trans_hom]
  simp only [asIso_hom, imageToKernel', Category.assoc, kernel.lift_ι,
    Abelian.imageIsoImage_hom_comp_image_ι]
  exact connectingCokernelIsoImage_projection S hS

end CategoryTheory.Limits.SequentialConnecting
