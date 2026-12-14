/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonCoefficients
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.KernelComparisonExactTarget

/-!
# Original kernel classes and their first-derived lifts

A morphism into the original coefficient kernel whose ambient image is
zero defines an actual obstruction class. A projective source of the
original epimorphism gives its unique first-derived lift. The lift is
additive and commutes with probe maps, original-arrow maps, coefficients
and exact targets through the published canonical boundary laws.

For a projective probe, a first-derived lift exists without projectivity
of the original source. This existence assertion does not choose a natural
lift. Its fibre consists exactly of the preceding derived relations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.LeftDerivedDelta

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasProjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
  {X Y : C} (f : X ⟶ Y) [Epi f] {P : D}
  (c : P ⟶ F.obj (kernel f)) (hc : c ≫ F.map (kernel.ι f) = 0)

private def liftKernelClass : P ⟶ kernel (kernelComparison f F) :=
  kernel.lift _ c (by
    apply (cancel_mono (kernel.ι (F.map f))).1
    simpa only [Category.assoc, kernelComparison_comp_ι, zero_comp] using hc)

include hc in
/-- A projective probe admits a lift through the actual epic derived boundary. -/
theorem exists_firstDerived_kernelClass [Projective P] :
    ∃ t : P ⟶ (F.leftDerived 1).obj Y, t ≫ kernelComparisonDelta F f = c := by
  haveI boundaryEpi := kernelComparisonBoundary_epi F f
  refine ⟨Projective.factorThru (liftKernelClass F f c hc)
    (kernelComparisonBoundary F f), ?_⟩
  rw [← kernelComparisonBoundary_ι F f, ← Category.assoc,
    Projective.factorThru_comp]
  exact kernel.lift_ι _ _ _

/-- A projective probe sees exactly the preceding derived relations in a boundary fibre. -/
theorem kernelComparisonBoundary_fibre [Projective P]
    (u v : P ⟶ (F.leftDerived 1).obj Y) :
    u ≫ kernelComparisonBoundary F f = v ≫ kernelComparisonBoundary F f ↔
      ∃ w : P ⟶ (F.leftDerived 1).obj X, (w ≫ (F.leftDerived 1).map f) = u - v := by
  constructor
  · intro h
    have hz : (u - v) ≫ kernelComparisonBoundary F f = 0 := by
      rw [Preadditive.sub_comp, h, sub_self]
    let t := kernel.lift (kernelComparisonBoundary F f) (u - v) hz
    let e := kernel.lift (kernelComparisonBoundary F f) ((F.leftDerived 1).map f)
      (leftDerived_map_comp_kernelComparisonBoundary F f)
    haveI relationEpi : Epi e := (kernelComparisonBoundary_exact F f).epi_kernelLift
    refine ⟨Projective.factorThru t e, ?_⟩
    have hw := congrArg (fun a => a ≫ kernel.ι (kernelComparisonBoundary F f))
      (Projective.factorThru_comp t e)
    simpa only [t, e, Category.assoc, kernel.lift_ι] using hw
  · rintro ⟨w, hw⟩
    apply sub_eq_zero.mp
    rw [← Preadditive.sub_comp, ← hw, Category.assoc,
      leftDerived_map_comp_kernelComparisonBoundary, comp_zero]

/-- The same relation criterion holds for the original degree-zero kernel reader. -/
theorem kernelComparisonDelta_fibre [Projective P]
    (u v : P ⟶ (F.leftDerived 1).obj Y) :
    u ≫ kernelComparisonDelta F f = v ≫ kernelComparisonDelta F f ↔
      ∃ w : P ⟶ (F.leftDerived 1).obj X, (w ≫ (F.leftDerived 1).map f) = u - v := by
  rw [← kernelComparisonBoundary_fibre F f u v]
  constructor
  · intro h
    apply (cancel_mono (kernel.ι (kernelComparison f F))).1
    simpa only [Category.assoc, kernelComparisonBoundary_ι] using h
  · intro h
    simpa only [Category.assoc, kernelComparisonBoundary_ι] using
      congrArg (fun t => t ≫ kernel.ι (kernelComparison f F)) h

section ProjectiveSource

variable [Projective X]

private theorem deltaMono : Mono (kernelComparisonDelta F f) := by
  rw [← kernelComparisonFirstDerivedIso_hom_ι F f]
  infer_instance

/-- Projectivity of the original source gives the canonical lift of the original class. -/
def firstDerivedKernelClass : P ⟶ (F.leftDerived 1).obj Y :=
  liftKernelClass F f c hc ≫ (kernelComparisonFirstDerivedIso F f).inv

@[reassoc (attr := simp)]
theorem firstDerivedKernelClass_boundary :
    firstDerivedKernelClass F f c hc ≫ kernelComparisonDelta F f = c := by
  rw [← kernelComparisonFirstDerivedIso_hom_ι F f]
  simp only [firstDerivedKernelClass, liftKernelClass, Category.assoc,
    Iso.inv_hom_id_assoc, kernel.lift_ι]

/-- The lift is determined by its original ambient kernel class. -/
theorem firstDerivedKernelClass_unique (t : P ⟶ (F.leftDerived 1).obj Y)
    (ht : t ≫ kernelComparisonDelta F f = c) : t = firstDerivedKernelClass F f c hc := by
  haveI boundaryMono := deltaMono F f
  apply (cancel_mono (kernelComparisonDelta F f)).1
  rw [ht, firstDerivedKernelClass_boundary]

theorem firstDerivedKernelClass_ne_zero (h : c ≠ 0) :
    firstDerivedKernelClass F f c hc ≠ 0 := by
  intro ht
  exact h (by rw [← firstDerivedKernelClass_boundary F f c hc, ht, zero_comp])

@[simp]
theorem firstDerivedKernelClass_zero :
    firstDerivedKernelClass F f (0 : P ⟶ F.obj (kernel f)) (zero_comp _) = 0 := by
  haveI boundaryMono := deltaMono F f
  apply (cancel_mono (kernelComparisonDelta F f)).1
  simp only [firstDerivedKernelClass_boundary, zero_comp]

theorem firstDerivedKernelClass_add (d : P ⟶ F.obj (kernel f))
    (hd : d ≫ F.map (kernel.ι f) = 0) :
    firstDerivedKernelClass F f (c + d) (by rw [Preadditive.add_comp, hc, hd, zero_add]) =
      firstDerivedKernelClass F f c hc + firstDerivedKernelClass F f d hd := by
  haveI boundaryMono := deltaMono F f
  apply (cancel_mono (kernelComparisonDelta F f)).1
  simp only [Preadditive.add_comp, firstDerivedKernelClass_boundary]

theorem firstDerivedKernelClass_zsmul (r : ℤ) :
    firstDerivedKernelClass F f (r • c) (by rw [Preadditive.zsmul_comp, hc, smul_zero]) =
      r • firstDerivedKernelClass F f c hc := by
  haveI boundaryMono := deltaMono F f
  apply (cancel_mono (kernelComparisonDelta F f)).1
  simp only [Preadditive.zsmul_comp, firstDerivedKernelClass_boundary]

/-- Precomposition changes the probe while retaining the same original class. -/
@[reassoc]
theorem firstDerivedKernelClass_precompose {Q : D} (u : Q ⟶ P) :
    firstDerivedKernelClass F f (u ≫ c) (by rw [Category.assoc, hc, comp_zero]) =
      u ≫ firstDerivedKernelClass F f c hc := by
  haveI boundaryMono := deltaMono F f
  apply (cancel_mono (kernelComparisonDelta F f)).1
  simp only [Category.assoc, firstDerivedKernelClass_boundary]

section OriginalArrow

variable {X' Y' : C} (g : X' ⟶ Y') [Epi g] [Projective X']
  (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)

include hc in
theorem originalKernelClass_arrow_zero :
    (c ≫ F.map (kernel.map f g a b w)) ≫ F.map (kernel.ι g) = 0 := by
  rw [Category.assoc, ← F.map_comp]
  simp only [kernel.map, kernel.lift_ι]
  rw [F.map_comp, ← Category.assoc, hc, zero_comp]

/-- The lift of the mapped original class is the map of the original lift. -/
@[reassoc]
theorem firstDerivedKernelClass_arrow :
    firstDerivedKernelClass F g (c ≫ F.map (kernel.map f g a b w))
        (originalKernelClass_arrow_zero F f c hc g a b w) =
      firstDerivedKernelClass F f c hc ≫ (F.leftDerived 1).map b := by
  haveI boundaryMono := deltaMono F g
  apply (cancel_mono (kernelComparisonDelta F g)).1
  rw [firstDerivedKernelClass_boundary]
  have h := congrArg (fun t => t ≫ kernel.ι (kernelComparison g F))
    (kernelComparisonBoundary_naturality F f g a b w)
  have hδ : (F.leftDerived 1).map b ≫ kernelComparisonDelta F g =
      kernelComparisonDelta F f ≫ F.map (kernel.map f g a b w) := by
    simpa only [Category.assoc, kernelComparisonBoundary_ι,
      kernelComparisonObstructionMap_ι, kernelComparisonBoundary_ι_assoc] using h
  simp only [Category.assoc, hδ, firstDerivedKernelClass_boundary_assoc]

end OriginalArrow

section Coefficient

variable {G : C ⥤ D} [G.Additive] [PreservesFiniteColimits G] (α : F ⟶ G)

include hc in
theorem originalKernelClass_coefficient_zero :
    (c ≫ α.app (kernel f)) ≫ G.map (kernel.ι f) = 0 := by
  rw [Category.assoc, ← α.naturality (kernel.ι f), ← Category.assoc, hc, zero_comp]

/-- Arbitrary coefficients map the same raw class before the canonical derived lift. -/
@[reassoc]
theorem firstDerivedKernelClass_coefficient :
    firstDerivedKernelClass G f (c ≫ α.app (kernel f))
        (originalKernelClass_coefficient_zero F f c hc α) =
      firstDerivedKernelClass F f c hc ≫ (α.leftDerived 1).app Y := by
  haveI boundaryMono := deltaMono G f
  apply (cancel_mono (kernelComparisonDelta G f)).1
  rw [firstDerivedKernelClass_boundary]
  have h := congrArg (fun t => t ≫ kernel.ι (kernelComparison f G))
    (kernelComparisonBoundary_coefficient α f)
  have hδ : (α.leftDerived 1).app Y ≫ kernelComparisonDelta G f =
      kernelComparisonDelta F f ≫ α.app (kernel f) := by
    simpa only [Category.assoc, kernelComparisonBoundary_ι,
      kernelComparisonCoefficientMap_ι, kernelComparisonBoundary_ι_assoc] using h
  simp only [Category.assoc, hδ, firstDerivedKernelClass_boundary_assoc]

end Coefficient

section ExactTarget

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

include hc in
theorem originalKernelClass_exactTarget_zero :
    H.map c ≫ (F ⋙ H).map (kernel.ι f) = 0 := by
  change H.map c ≫ H.map (F.map (kernel.ι f)) = 0
  rw [← H.map_comp, hc, H.map_zero]

/-- Exact targets carry the original class through the actual native derived composition. -/
@[reassoc]
theorem firstDerivedKernelClass_exactTarget :
    firstDerivedKernelClass (F ⋙ H) f (H.map c)
        (originalKernelClass_exactTarget_zero F f c hc H) =
      H.map (firstDerivedKernelClass F f c hc) ≫
        (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y := by
  haveI boundaryMono := deltaMono (F ⋙ H) f
  apply (cancel_mono (kernelComparisonDelta (F ⋙ H) f)).1
  rw [firstDerivedKernelClass_boundary]
  have h := congrArg (fun t => t ≫ kernel.ι (kernelComparison f (F ⋙ H)))
    (kernelComparisonBoundary_exactTarget F H f)
  have hδ : (F.leftDerivedCompIsoOfPreservesHomology H 1).hom.app Y ≫
      kernelComparisonDelta (F ⋙ H) f = H.map (kernelComparisonDelta F f) := by
    simpa only [Category.assoc, kernelComparisonTargetIso_hom_ι,
      kernelComparisonBoundary_ι, kernelComparisonBoundary_ι_assoc, ← H.map_comp] using h.symm
  simp only [Category.assoc, hδ, ← H.map_comp, firstDerivedKernelClass_boundary]

end ExactTarget
end ProjectiveSource

end CategoryTheory.LeftDerivedDelta
