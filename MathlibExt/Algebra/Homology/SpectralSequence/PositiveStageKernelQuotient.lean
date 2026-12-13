/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageInfinityMap
public import MathlibExt.Algebra.Homology.SpectralSequence.InitialFirstCoordinateSupport

/-!
# Positive-stage kernel quotients and finite-support boundary naturality

A full spectral-sequence morphism maps each positive recursive stage and its
projection kernel. Native cokernel maps give the corresponding finite quotient
map, retaining the actual projection to page r₀+k+1. These maps preserve
identity and composition and form a functor canonically isomorphic to that
same page evaluation. For cohomological sequences with initial lower support,
the finite-to-infinity boundary comparison commutes with the published genuine
infinity-boundary map through the original initial-page inclusions.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence

open CategoryTheory Limits HomologicalComplex

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  {κ : Type w} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {S T U : SpectralSequence C c r₀}

/-- The positive-stage projection square induces the actual boundary-kernel map. -/
def positiveStageBoundaryKernelMap (φ : S ⟶ T) (i : κ) (k : ℕ) :
    kernel (initialPageStage S i (k + 1)).proj ⟶
      kernel (initialPageStage T i (k + 1)).proj :=
  kernel.map _ _ (initialPageStageMap φ i (k + 1)).hom
    (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i
    (initialPageStageMap_proj φ i (k + 1)).symm

@[reassoc]
theorem positiveStageBoundaryKernelMap_ι (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveStageBoundaryKernelMap φ i k ≫ kernel.ι (initialPageStage T i (k + 1)).proj =
      kernel.ι (initialPageStage S i (k + 1)).proj ≫ (initialPageStageMap φ i (k + 1)).hom := by
  simp only [positiveStageBoundaryKernelMap, kernel.map, kernel.lift_ι]

/-- The kernel map retains the original boundary inclusion into the initial page. -/
@[reassoc]
theorem positiveStageBoundaryKernelMap_incl (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveStageBoundaryKernelMap φ i k ≫ kernel.ι (initialPageStage T i (k + 1)).proj ≫
      (initialPageStage T i (k + 1)).incl =
        kernel.ι (initialPageStage S i (k + 1)).proj ≫ (initialPageStage S i (k + 1)).incl ≫
          (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i := by
  rw [← Category.assoc, positiveStageBoundaryKernelMap_ι,
    Category.assoc, initialPageStageMap_incl]

/-- Native cokernel functoriality gives the positive-stage finite quotient map. -/
def positiveStageKernelQuotientMap (φ : S ⟶ T) (i : κ) (k : ℕ) :
    cokernel (kernel.ι (initialPageStage S i (k + 1)).proj) ⟶
      cokernel (kernel.ι (initialPageStage T i (k + 1)).proj) :=
  cokernel.map _ _ (positiveStageBoundaryKernelMap φ i k)
    (initialPageStageMap φ i (k + 1)).hom
    (positiveStageBoundaryKernelMap_ι φ i k).symm

@[reassoc]
theorem positiveStageKernelQuotientMap_π (φ : S ⟶ T) (i : κ) (k : ℕ) :
    cokernel.π (kernel.ι (initialPageStage S i (k + 1)).proj) ≫
      positiveStageKernelQuotientMap φ i k =
        (initialPageStageMap φ i (k + 1)).hom ≫
          cokernel.π (kernel.ι (initialPageStage T i (k + 1)).proj) := by
  simp only [positiveStageKernelQuotientMap, cokernel.map, cokernel.π_desc]

/-- The finite quotient charts preserve the actual full morphism on the corresponding page. -/
@[reassoc]
theorem positiveStageKernelQuotientMap_chart (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveStageKernelQuotientMap φ i k ≫ (initialPageStageKernelQuotientIso T i (k + 1)).hom =
      (initialPageStageKernelQuotientIso S i (k + 1)).hom ≫
        (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i := by
  apply (cancel_epi (cokernel.π (kernel.ι (initialPageStage S i (k + 1)).proj))).1
  simp only [Category.assoc, positiveStageKernelQuotientMap_π_assoc,
    initialPageStageKernelQuotientIso_π, initialPageStageKernelQuotientIso_π_assoc,
    initialPageStageMap_proj]

/-- The inverse finite-page charts retain the same full morphism and quotient map. -/
@[reassoc]
theorem positiveStageKernelQuotientMap_inverse_chart (φ : S ⟶ T) (i : κ) (k : ℕ) :
    (initialPageStageKernelQuotientIso S i (k + 1)).inv ≫
      positiveStageKernelQuotientMap φ i k =
        (φ.hom (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega)).f i ≫
          (initialPageStageKernelQuotientIso T i (k + 1)).inv := by
  apply (cancel_mono (initialPageStageKernelQuotientIso T i (k + 1)).hom).1
  simp only [Category.assoc, positiveStageKernelQuotientMap_chart,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

theorem positiveStageKernelQuotientMap_id (S : SpectralSequence C c r₀) (i : κ) (k : ℕ) :
    positiveStageKernelQuotientMap (𝟙 S) i k = 𝟙 _ := by
  apply (cancel_mono (initialPageStageKernelQuotientIso S i (k + 1)).hom).1
  simpa using positiveStageKernelQuotientMap_chart (𝟙 S) i k

theorem positiveStageKernelQuotientMap_comp (φ : S ⟶ T) (ψ : T ⟶ U) (i : κ) (k : ℕ) :
    positiveStageKernelQuotientMap (φ ≫ ψ) i k =
      positiveStageKernelQuotientMap φ i k ≫ positiveStageKernelQuotientMap ψ i k := by
  apply (cancel_mono (initialPageStageKernelQuotientIso U i (k + 1)).hom).1
  simp [Category.assoc, positiveStageKernelQuotientMap_chart,
    positiveStageKernelQuotientMap_chart_assoc]

/-- The actual positive-stage finite quotients are functorial in full morphisms. -/
def positiveStageKernelQuotientFunctor (C : Type u) [Category.{v} C] [Abelian C]
    (c : ℤ → ComplexShape κ) (r₀ : ℤ) (i : κ) (k : ℕ) : SpectralSequence C c r₀ ⥤ C where
  obj S := cokernel (kernel.ι (initialPageStage S i (k + 1)).proj)
  map φ := positiveStageKernelQuotientMap φ i k
  map_id S := positiveStageKernelQuotientMap_id S i k
  map_comp φ ψ := positiveStageKernelQuotientMap_comp φ ψ i k

/-- This is the original page evaluation, with the native finite quotient chart as component. -/
def positiveStageKernelQuotientPageIso (C : Type u) [Category.{v} C] [Abelian C]
    (c : ℤ → ComplexShape κ) (r₀ : ℤ) (i : κ) (k : ℕ) :
    positiveStageKernelQuotientFunctor C c r₀ i k ≅
      pageFunctor C c r₀ (r₀ + ((k + 1 : ℕ) : ℤ)) (by omega) ⋙
        HomologicalComplex.eval C (c (r₀ + ((k + 1 : ℕ) : ℤ))) i :=
  NatIso.ofComponents (fun S => initialPageStageKernelQuotientIso S i (k + 1))
    (fun φ => positiveStageKernelQuotientMap_chart φ i k)

/-- The same native kernel map induces the map of the original finite boundary subobjects. -/
def positiveStageBoundarySubobjectMap (φ : S ⟶ T) (i : κ) (k : ℕ) :
    (initialPageBoundarySubobject S i (k + 1) : C) ⟶
      (initialPageBoundarySubobject T i (k + 1) : C) := by
  letI := (initialPageStage S i (k + 1)).mono_incl
  letI := (initialPageStage T i (k + 1)).mono_incl
  exact (Subobject.underlyingIso (kernel.ι (initialPageStage S i (k + 1)).proj ≫
      (initialPageStage S i (k + 1)).incl)).hom ≫ positiveStageBoundaryKernelMap φ i k ≫
    (Subobject.underlyingIso (kernel.ι (initialPageStage T i (k + 1)).proj ≫
      (initialPageStage T i (k + 1)).incl)).inv

@[reassoc]
theorem positiveStageBoundarySubobjectMap_arrow (φ : S ⟶ T) (i : κ) (k : ℕ) :
    positiveStageBoundarySubobjectMap φ i k ≫ (initialPageBoundarySubobject T i (k + 1)).arrow =
      (initialPageBoundarySubobject S i (k + 1)).arrow ≫
        (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i := by
  letI := (initialPageStage S i (k + 1)).mono_incl
  letI := (initialPageStage T i (k + 1)).mono_incl
  let fS := kernel.ι (initialPageStage S i (k + 1)).proj ≫ (initialPageStage S i (k + 1)).incl
  let fT := kernel.ι (initialPageStage T i (k + 1)).proj ≫ (initialPageStage T i (k + 1)).incl
  change ((Subobject.underlyingIso fS).hom ≫ positiveStageBoundaryKernelMap φ i k ≫
    (Subobject.underlyingIso fT).inv) ≫ (Subobject.mk fT).arrow =
      (Subobject.mk fS).arrow ≫ (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i
  rw [Category.assoc, Category.assoc, Subobject.underlyingIso_arrow]
  calc
    (Subobject.underlyingIso fS).hom ≫ positiveStageBoundaryKernelMap φ i k ≫ fT =
        (Subobject.underlyingIso fS).hom ≫ fS ≫
          (φ.hom (r₀ + ((0 : ℕ) : ℤ)) (by omega)).f i := by
      dsimp only [fS, fT]
      simp only [Category.assoc, positiveStageBoundaryKernelMap_incl]
    _ = _ := by rw [← Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  {E F : SpectralSequence C (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀}

/-- Initial lower support earns a positive finite-stage comparison with the genuine boundary union. -/
def supportedPositiveBoundaryInfinityIso (S : SpectralSequence C
    (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀) (a p q : ℤ)
    (hS : ∀ x y : ℤ, x < a → IsZero ((S.page r₀ le_rfl).X (x, y))) :
    (initialPageBoundarySubobject S (p, q)
      (InitialFirstCoordinateSupport.incomingStabilityOffset a r₀ p + 1) : C) ≅
        (initialPageBoundariesInfinity S (p, q) : C) :=
  Subobject.isoOfEq _ _
    ((InitialFirstCoordinateSupport.boundary_subobject_eq_finite S a hS p q _ (by omega)).trans
      (InitialFirstCoordinateSupport.boundariesInfinity_eq_finite S a hS p q).symm)

@[reassoc]
theorem supportedPositiveBoundaryInfinityIso_hom_arrow (S : SpectralSequence C
    (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀) (a p q : ℤ)
    (hS : ∀ x y : ℤ, x < a → IsZero ((S.page r₀ le_rfl).X (x, y))) :
    (supportedPositiveBoundaryInfinityIso S a p q hS).hom ≫
      (initialPageBoundariesInfinity S (p, q)).arrow =
        (initialPageBoundarySubobject S (p, q)
          (InitialFirstCoordinateSupport.incomingStabilityOffset a r₀ p + 1)).arrow := by
  simp only [supportedPositiveBoundaryInfinityIso, Subobject.isoOfEq_hom, Subobject.ofLE_arrow]

/-- The inverse support comparison also retains the original initial-page inclusion. -/
@[reassoc]
theorem supportedPositiveBoundaryInfinityIso_inv_arrow (S : SpectralSequence C
    (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀) (a p q : ℤ)
    (hS : ∀ x y : ℤ, x < a → IsZero ((S.page r₀ le_rfl).X (x, y))) :
    (supportedPositiveBoundaryInfinityIso S a p q hS).inv ≫
      (initialPageBoundarySubobject S (p, q)
        (InitialFirstCoordinateSupport.incomingStabilityOffset a r₀ p + 1)).arrow =
          (initialPageBoundariesInfinity S (p, q)).arrow := by
  simp only [supportedPositiveBoundaryInfinityIso, Subobject.isoOfEq_inv, Subobject.ofLE_arrow]

/-- The earned finite-support chart intertwines the published arbitrary infinity-boundary map. -/
theorem supportedPositiveBoundaryInfinityIso_naturality (φ : E ⟶ F) (a p q : ℤ)
    (hE : ∀ x y : ℤ, x < a → IsZero ((E.page r₀ le_rfl).X (x, y)))
    (hF : ∀ x y : ℤ, x < a → IsZero ((F.page r₀ le_rfl).X (x, y))) :
    (supportedPositiveBoundaryInfinityIso E a p q hE).hom ≫
      initialPageBoundariesInfinityMap φ (p, q) =
        positiveStageBoundarySubobjectMap φ (p, q)
          (InitialFirstCoordinateSupport.incomingStabilityOffset a r₀ p) ≫
            (supportedPositiveBoundaryInfinityIso F a p q hF).hom := by
  apply (cancel_mono (initialPageBoundariesInfinity F (p, q)).arrow).1
  simp only [Category.assoc, initialPageBoundariesInfinityMap_arrow,
    supportedPositiveBoundaryInfinityIso_hom_arrow,
    supportedPositiveBoundaryInfinityIso_hom_arrow_assoc, positiveStageBoundarySubobjectMap_arrow]

end CategoryTheory.SpectralSequence
