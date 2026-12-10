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

public import MathlibExt.Algebra.Homology.ResolutionProductTailInfinityBoundaryDescent
public import MathlibExt.Algebra.Homology.ResolutionProductTailBoundedConvergence
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels

/-!
# Actual infinite boundaries and graded product-total cohomology for CE models

The resolution coordinate of the supplied CE model vanishes below zero.
Consequently the actual finite right endpoint reaches the original total.
The genuine infinite boundary union is the actual full-total boundary, and
the quotient of physical actual cycles by that union is the actual image
filtration grade. No lower bound on the original complex is imposed.

The resulting infinity-page sequence retains the adjacent Milnor kernel;
neither its vanishing nor the original weak-convergence conclusion is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v w uC vC uD vD

namespace CategoryTheory.Abelian.SpectralObject

variable {D : Type u} [Category.{v} D] [Abelian D]
  {ι : Type w} [Category ι] (X : SpectralObject D ι)
  {i j k l : ι} (g : i ⟶ j) (h : j ⟶ k) (a : k ⟶ l)
  (h' : j ⟶ l) (ha : h ≫ a = h') (n₀ n₁ : ℤ) (hn : n₀ + 1 = n₁)

/-- Enlarging the right endpoint enlarges the actual incoming boundary image. -/
theorem incomingBoundaryImage_le :
    Subobject.mk (image.ι (X.δ g h n₀ n₁ hn)) ≤
      Subobject.mk (image.ι (X.δ g h' n₀ n₁ hn)) := by
  let t := (X.H n₀).map (twoδ₂Toδ₁ h a h' ha)
  have hδ : X.δ g h n₀ n₁ hn = t ≫ X.δ g h' n₀ n₁ hn := by
    simpa only [t, Functor.map_id, Category.comp_id] using
      (X.δ_naturality g h g h' (𝟙 _) (twoδ₂Toδ₁ h a h' ha)
        n₀ n₁ (by cat_disch) hn).symm
  apply Subobject.mk_le_mk_of_comm
    ((image.eqToIso hδ).hom ≫ image.preComp t (X.δ g h' n₀ n₁ hn))
  rw [Category.assoc, image.preComp_ι, ← image.eq_fac]

/-- An invertible actual right-interval map identifies the incoming images. -/
theorem incomingBoundaryImage_eq
    [IsIso ((X.H n₀).map (twoδ₂Toδ₁ h a h' ha))] :
    Subobject.mk (image.ι (X.δ g h n₀ n₁ hn)) =
      Subobject.mk (image.ι (X.δ g h' n₀ n₁ hn)) := by
  let t := (X.H n₀).map (twoδ₂Toδ₁ h a h' ha)
  have hδ : X.δ g h n₀ n₁ hn = t ≫ X.δ g h' n₀ n₁ hn := by
    simpa only [t, Functor.map_id, Category.comp_id] using
      (X.δ_naturality g h g h' (𝟙 _) (twoδ₂Toδ₁ h a h' ha)
        n₀ n₁ (by cat_disch) hn).symm
  let e := image.eqToIso hδ ≪≫ asIso (image.preComp t (X.δ g h' n₀ n₁ hn))
  apply Subobject.mk_eq_mk_of_comm _ _ e
  dsimp only [e, Iso.trans_hom, asIso_hom]
  rw [Category.assoc, image.preComp_ι, ← image.eq_fac]

end CategoryTheory.Abelian.SpectralObject

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- The original first-page comparison, read from its literal interval cuts. -/
def dualResolutionLiteralIntervalToPhysical (p q : ℤ) :
    (K.dualResolutionTailSpectralObject.H (p + q)).obj
        (mk₁ (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))) ⟶
      (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q) :=
  (K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl).inv ≫
      (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom

instance dualResolutionLiteralIntervalToPhysical_isIso (p q : ℤ) :
    IsIso (K.dualResolutionLiteralIntervalToPhysical p q) := by
  dsimp only [dualResolutionLiteralIntervalToPhysical]
  infer_instance

/-- The actual finite incoming boundary image in physical first-layer cohomology. -/
def dualResolutionFiniteIncomingBoundaryImage (p q : ℤ) (k : ℕ) :
    Subobject ((cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q)) :=
  (Subobject.map (K.dualResolutionLiteralIntervalToPhysical p q)).obj
    (Subobject.mk (image.ι (K.dualResolutionTailSpectralObject.δ
      (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      (homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp))
      (p + q - 1) (p + q) (by omega))))

/-- The original cut-to-total incoming boundary image in the same physical object. -/
def dualResolutionFullIncomingBoundaryImage (p q : ℤ) :
    Subobject ((cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q)) :=
  (Subobject.map (K.dualResolutionLiteralIntervalToPhysical p q)).obj
    (Subobject.mk (image.ι (K.dualResolutionTailSpectralObject.δ
      (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp))
      (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top))
      (p + q - 1) (p + q) (by omega))))

/-- The actual finite-stage boundary kernel is the actual finite incoming image. -/
theorem dualResolutionFiniteBoundary_eq_incoming_image (p q : ℤ) (k : ℕ) :
    Subobject.mk (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
      (K.dualResolutionFiniteCycleStage p q k).incl ≫
        (K.dualResolutionTailSpectralSequenceE1PhysicalIso p q).hom) =
      K.dualResolutionFiniteIncomingBoundaryImage p q k := by
  let X := K.dualResolutionTailSpectralObject
  let n := p + q
  let f := homOfLE (show ((-p - 1 - (k : ℤ) : ℤ) : EInt) ≤
    ((-p - 1 : ℤ) : EInt) by simp <;> omega)
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let e := X.spectralSequencePageXIso coreE₁DecreasingCohomological
    (1 + (k : ℤ)) (by omega) (p, q)
    ((-p - 1 - (k : ℤ) : ℤ) : EInt) ((-p - 1 : ℤ) : EInt)
    ((-p : ℤ) : EInt) ((-p + (k : ℤ) : ℤ) : EInt)
    (by congr 1 <;> omega) rfl rfl (by congr 1 <;> omega)
    (n - 1) n (n + 1) rfl (by omega) rfl
  let eK := kernel.mapIso (K.dualResolutionFiniteCycleStage p q k).proj
    (X.πE f g h (n - 1) n (n + 1) (by omega) rfl) (Iso.refl _) e (by
      simp only [dualResolutionFiniteCycleStage, e, X, n, f, g, h,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.refl_hom, Category.id_comp])
  have hK : eK.hom ≫ kernel.ι (X.πE f g h (n - 1) n (n + 1) (by omega) rfl) =
      kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj := by
    simp only [eK, kernel.mapIso_hom, kernel.map_ι, Iso.refl_hom, Category.comp_id]
  have hB : Subobject.mk (kernel.ι (K.dualResolutionFiniteCycleStage p q k).proj ≫
      X.iCycles f g n) = Subobject.mk
        (kernel.ι (X.πE f g h (n - 1) n (n + 1) (by omega) rfl) ≫ X.iCycles f g n) := by
    apply Subobject.mk_eq_mk_of_comm _ _ eK
    rw [← Category.assoc, hK]
  have hI := hB.trans (X.pageBoundarySubobject_eq_connecting_image
    f g h (n - 1) n (n + 1) (by omega) rfl)
  have hM := congrArg (fun B =>
    (Subobject.map (K.dualResolutionLiteralIntervalToPhysical p q)).obj B) hI
  simpa only [dualResolutionFiniteIncomingBoundaryImage, dualResolutionFiniteCycleStage,
    dualResolutionLiteralIntervalToPhysical, X, n, f, g, h,
    Subobject.map_mk, Category.assoc] using hM

/-- The full incoming image is the actual kernel of the full-image-to-grade map. -/
theorem dualResolutionFullIncomingBoundary_eq_fullTotalBoundary (p q : ℤ) :
    K.dualResolutionFullIncomingBoundaryImage p q =
      Subobject.mk (K.dualResolutionFullTotalBoundaryInFirstLayer p (p + q)) := by
  have hcut : -(p + 1) = -p - 1 := by omega
  have h := K.dualResolutionFullTotalBoundarySubobject_eq_incoming_image p (p + q)
  simpa only [dualResolutionFullIncomingBoundaryImage,
    dualResolutionLiteralIntervalToPhysical, dualResolutionTailSpectralSequenceE1PhysicalIso,
    Subobject.map_mk, Iso.trans_hom, hcut, Category.assoc, Iso.inv_hom_id_assoc] using h.symm

/-- Each finite incoming image is included in the full-total incoming image. -/
theorem dualResolutionFiniteIncomingBoundary_le_full (p q : ℤ) (k : ℕ) :
    K.dualResolutionFiniteIncomingBoundaryImage p q k ≤
      K.dualResolutionFullIncomingBoundaryImage p q := by
  let X := K.dualResolutionTailSpectralObject
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let a := homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)
  let h' := homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)
  exact leOfHom ((Subobject.map (K.dualResolutionLiteralIntervalToPhysical p q)).map
    (homOfLE (X.incomingBoundaryImage_le g h a h' (Subsingleton.elim _ _)
      (p + q - 1) (p + q) (by omega))))

/-- An actual invertible endpoint map identifies the corresponding interval
cohomology map. This is a quotient-map computation, not a convergence input. -/
theorem dualResolutionFiniteRightIntervalMap_isIso (p q : ℤ) (k : ℕ)
    [IsIso (K.dualResolutionTailEIntFunctor.map
      (homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)))] :
    IsIso ((K.dualResolutionTailSpectralObject.H (p + q - 1)).map
      (twoδ₂Toδ₁
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp))
        (homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top))
        (homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)) (Subsingleton.elim _ _))) := by
  let F := K.dualResolutionTailEIntFunctor
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let a := homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)
  let h' := homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)
  let β := twoδ₂Toδ₁ h a h' (Subsingleton.elim _ _)
  let e := cokernel.mapIso (F.map h) (F.map h') (Iso.refl _) (asIso (F.map a)) (by
    simp only [Iso.refl_hom, asIso_hom, Category.id_comp]
    rw [← F.map_comp]
    exact F.congr_map (Subsingleton.elim _ _))
  have he : (intervalQuotientFunctor F).map β = e.hom := by
    simp only [β, e, intervalQuotientFunctor, cokernel.mapIso_hom,
      Iso.refl_hom, asIso_hom, Functor.map_id]
  letI : IsIso ((intervalQuotientFunctor F).map β) := by rw [he]; infer_instance
  change IsIso ((HomologicalComplex.homologyFunctor D (.up ℤ) (p + q - 1)).map
    ((intervalQuotientFunctor F).map β))
  infer_instance

/-- At an invertible actual finite endpoint, the incoming boundary is already full. -/
theorem dualResolutionFiniteIncomingBoundary_eq_full (p q : ℤ) (k : ℕ)
    [IsIso (K.dualResolutionTailEIntFunctor.map
      (homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)))] :
    K.dualResolutionFiniteIncomingBoundaryImage p q k =
      K.dualResolutionFullIncomingBoundaryImage p q := by
  let X := K.dualResolutionTailSpectralObject
  let g := homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)
  let h := homOfLE (show ((-p : ℤ) : EInt) ≤ ((-p + (k : ℤ) : ℤ) : EInt) by simp)
  let a := homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top)
  let h' := homOfLE (show ((-p : ℤ) : EInt) ≤ ⊤ from le_top)
  letI := K.dualResolutionFiniteRightIntervalMap_isIso p q k
  exact congrArg (fun B =>
    (Subobject.map (K.dualResolutionLiteralIntervalToPhysical p q)).obj B)
      (X.incomingBoundaryImage_eq g h a h' (Subsingleton.elim _ _)
        (p + q - 1) (p + q) (by omega))

/-- The actual cycles map epically to the physical image-filtration grade. -/
def dualResolutionActualCyclesToGraded (p n : ℤ) :
    kernel (K.dualResolutionTailFirstLayerConnecting p n) ⟶
      K.dualResolutionTailHomologyGraded p n :=
  (K.dualResolutionTailFirstLayerImageKernelIso p n).inv ≫
    K.dualResolutionFullImageToGraded p n

instance dualResolutionActualCyclesToGraded_epi (p n : ℤ) :
    Epi (K.dualResolutionActualCyclesToGraded p n) := by
  letI := K.dualResolutionFullImageToGraded_epi p n
  dsimp only [dualResolutionActualCyclesToGraded]
  infer_instance

/-- The kernel of the physical actual-cycle grade map is the original full-total boundary. -/
def dualResolutionActualCyclesFullBoundaryKernelIso (p n : ℤ) :
    kernel (K.dualResolutionActualCyclesToGraded p n) ≅
      K.dualResolutionFullTotalBoundary p n :=
  kernel.mapIso _ _ (K.dualResolutionTailFirstLayerImageKernelIso p n).symm
    (Iso.refl _) (by simp only [dualResolutionActualCyclesToGraded, Iso.symm_hom,
      Iso.refl_hom, Category.comp_id])

@[reassoc]
theorem dualResolutionActualCyclesFullBoundaryKernelIso_inclusion (p n : ℤ) :
    (K.dualResolutionActualCyclesFullBoundaryKernelIso p n).hom ≫
        K.dualResolutionFullTotalBoundaryInFirstLayer p n =
      kernel.ι (K.dualResolutionActualCyclesToGraded p n) ≫
        kernel.ι (K.dualResolutionTailFirstLayerConnecting p n) := by
  let e := K.dualResolutionTailFirstLayerImageKernelIso p n
  have he : e.inv ≫ image.ι (HomologicalComplex.homologyMap
      (cokernel.π (K.dualResolutionTailMap p (p + 1) (by omega))) n) =
        kernel.ι (K.dualResolutionTailFirstLayerConnecting p n) := by
    rw [← K.dualResolutionTailFirstLayerImageKernelIso_inclusion p n,
      ← Category.assoc, e.inv_hom_id, Category.id_comp]
  simp only [dualResolutionActualCyclesFullBoundaryKernelIso,
    dualResolutionFullTotalBoundaryInFirstLayer, kernel.mapIso_hom,
    kernel.map_ι_assoc, Iso.symm_hom, Category.assoc]
  rw [he]

section InfiniteBoundaries

variable [LocallySmall.{v} D] [WellPowered.{v} D] [HasWidePullbacks.{v} D]
  [HasCoproducts.{v} D] [HasCountableProducts D] [CountableAB4Star D]

/-- The SAME genuine infinite boundaries are the union of the actual incoming images. -/
theorem dualResolutionInitialBoundariesInfinityPhysical_eq_incoming_union (p q : ℤ) :
    K.dualResolutionInitialBoundariesInfinityPhysical p q =
      ⨆ k : ℕ, K.dualResolutionFiniteIncomingBoundaryImage p q k := by
  dsimp only [dualResolutionInitialBoundariesInfinityPhysical]
  rw [← Subobject.map_mk, Subobject.mk_arrow,
    K.dualResolutionInitialBoundariesInfinity_physical_kernels p q]
  exact iSup_congr (fun k => K.dualResolutionFiniteBoundary_eq_incoming_image p q k)

/-- Infinite boundaries are contained in the full-total boundary for any original tail model. -/
theorem dualResolutionInitialBoundariesInfinityPhysical_le_fullIncoming (p q : ℤ) :
    K.dualResolutionInitialBoundariesInfinityPhysical p q ≤
      K.dualResolutionFullIncomingBoundaryImage p q := by
  rw [K.dualResolutionInitialBoundariesInfinityPhysical_eq_incoming_union p q]
  exact iSup_le (fun k => K.dualResolutionFiniteIncomingBoundary_le_full p q k)

end InfiniteBoundaries

end HomologicalComplex₂

namespace CategoryTheory.CartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : CochainComplex C ℤ}
  (Q : CartanEilenbergResolutionInt A.op)
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

/-- The given CE resolution-coordinate vanishing survives the original coefficient functor. -/
theorem mappedResolutionNegative_isZero (a r : ℤ) (hr : r < 0) :
    IsZero (((F.op.mapBicomplexInt Q.bicomplex).X a).X r) :=
  F.op.map_isZero (Q.vanishes a r hr)

/-- The actual finite endpoint is the whole product total once its resolution cutoff is nonpositive. -/
theorem mappedFiniteEndpoint_isIso (p : ℤ) (k : ℕ) (hk : p ≤ (k : ℤ)) :
    IsIso ((F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailEIntFunctor.map
      (homOfLE (show ((-p + (k : ℤ) : ℤ) : EInt) ≤ ⊤ from le_top))) := by
  let K := F.op.mapBicomplexInt Q.bicomplex
  change IsIso (K.dualResolutionTailInclusion (-(-p + (k : ℤ))))
  exact K.dualResolutionTailInclusion_isIso_of_inner_bound 0
    (fun a r hr => mappedResolutionNegative_isZero F Q a r hr) _ (by omega)

variable [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D] [HasCountableProducts D] [CountableAB4Star D]

/-- For the actual supplied CE model, the genuine infinity-boundary union is
the full-total boundary. The endpoint property is proved from the original CE field. -/
theorem mappedInitialBoundariesInfinityPhysical_eq_fullTotalBoundary (p q : ℤ) :
    (F.op.mapBicomplexInt Q.bicomplex).dualResolutionInitialBoundariesInfinityPhysical p q =
      Subobject.mk ((F.op.mapBicomplexInt Q.bicomplex).
        dualResolutionFullTotalBoundaryInFirstLayer p (p + q)) := by
  let K := F.op.mapBicomplexInt Q.bicomplex
  let k : ℕ := p.toNat
  have hk : p ≤ (k : ℤ) := by dsimp only [k]; omega
  letI := mappedFiniteEndpoint_isIso F Q p k hk
  have hfinite := K.dualResolutionFiniteIncomingBoundary_eq_full p q k
  have hB : K.dualResolutionInitialBoundariesInfinityPhysical p q =
      K.dualResolutionFullIncomingBoundaryImage p q := by
    apply le_antisymm
    · exact K.dualResolutionInitialBoundariesInfinityPhysical_le_fullIncoming p q
    · rw [← hfinite, K.dualResolutionInitialBoundariesInfinityPhysical_eq_incoming_union p q]
      exact le_iSup (fun j : ℕ => K.dualResolutionFiniteIncomingBoundaryImage p q j) k
  exact hB.trans (K.dualResolutionFullIncomingBoundary_eq_fullTotalBoundary p q)

/-- Physical actual cycles modulo the SAME genuine infinite boundaries are
the original product-total image-filtration grade. No comparison is supplied as an input. -/
def mappedActualCyclesModuloInfiniteBoundariesGradedIso (p q : ℤ) :
    (F.op.mapBicomplexInt Q.bicomplex).dualResolutionActualCyclesModuloInfiniteBoundaries p q ≅
      (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailHomologyGraded p (p + q) := by
  let K := F.op.mapBicomplexInt Q.bicomplex
  let n := p + q
  let β := K.dualResolutionInitialBoundariesToActualCycles p q
  let ψ := K.dualResolutionActualCyclesToGraded p n
  let i := kernel.ι (K.dualResolutionTailFirstLayerConnecting p n)
  have hfull : Subobject.mk (kernel.ι ψ ≫ i) =
      Subobject.mk (K.dualResolutionFullTotalBoundaryInFirstLayer p n) :=
    Subobject.mk_eq_mk_of_comm _ _ (K.dualResolutionActualCyclesFullBoundaryKernelIso p n)
      (K.dualResolutionActualCyclesFullBoundaryKernelIso_inclusion p n)
  have hB : Subobject.mk (β ≫ i) = Subobject.mk (kernel.ι ψ ≫ i) := by
    rw [K.dualResolutionInitialBoundariesToActualCycles_ι p q, hfull]
    exact mappedInitialBoundariesInfinityPhysical_eq_fullTotalBoundary F Q p q
  let e := Subobject.isoOfMkEqMk (β ≫ i) (kernel.ι ψ ≫ i) hB
  have he : e.hom ≫ kernel.ι ψ = β := by
    apply (cancel_mono i).1
    simp only [e, Category.assoc, Subobject.isoOfMkEqMk_hom, Subobject.ofMkLEMk_comp]
  have hei : e.inv ≫ β = kernel.ι ψ := by
    rw [← he]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hβ : β ≫ ψ = 0 := by
    rw [← he, Category.assoc, kernel.condition, comp_zero]
  let hi : IsLimit (KernelFork.ofι β hβ) := KernelFork.IsLimit.ofι' β hβ (fun {Y} y hy =>
    ⟨kernel.lift ψ y hy ≫ e.inv, by rw [Category.assoc, hei, kernel.lift_ι]⟩)
  let S := ShortComplex.mk β ψ hβ
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S hi
      mono_f := inferInstance
      epi_g := K.dualResolutionActualCyclesToGraded_epi p n }
  exact (cokernelIsCokernel β).coconePointUniqueUpToIso hS.gIsCokernel

/-- The boundary quotient comparison retains the actual physical map to the grade. -/
@[reassoc]
theorem mappedActualCyclesModuloInfiniteBoundariesGradedIso_π (p q : ℤ) :
    cokernel.π ((F.op.mapBicomplexInt Q.bicomplex).
      dualResolutionInitialBoundariesToActualCycles p q) ≫
        (mappedActualCyclesModuloInfiniteBoundariesGradedIso F Q p q).hom =
      (F.op.mapBicomplexInt Q.bicomplex).dualResolutionActualCyclesToGraded p (p + q) := by
  unfold mappedActualCyclesModuloInfiniteBoundariesGradedIso
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

/-- The actual supplied CE model's infinity sequence with the genuine physical
grade as its first object and the unchanged adjacent Milnor kernel as its last. -/
def mappedInitialPageInfinityGradedObstructionShortComplex (p q : ℤ) : ShortComplex D := by
  let K := F.op.mapBicomplexInt Q.bicomplex
  let S := K.dualResolutionInitialPageInfinityObstructionShortComplex p q
  let e := mappedActualCyclesModuloInfiniteBoundariesGradedIso F Q p q
  exact ShortComplex.mk (e.inv ≫ S.f) S.g (by
    simp only [Category.assoc, S.zero, comp_zero])

/-- The actual graded/infinity/adjacent-obstruction sequence is short exact;
the adjacent object is retained rather than assumed to vanish. -/
theorem mappedInitialPageInfinityGradedObstructionShortComplex_shortExact (p q : ℤ) :
    (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).ShortExact := by
  let K := F.op.mapBicomplexInt Q.bicomplex
  let S := K.dualResolutionInitialPageInfinityObstructionShortComplex p q
  let e := mappedActualCyclesModuloInfiniteBoundariesGradedIso F Q p q
  let iso : S ≅ mappedInitialPageInfinityGradedObstructionShortComplex F Q p q :=
    ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
      (by simp only [mappedInitialPageInfinityGradedObstructionShortComplex,
        Category.assoc, Iso.hom_inv_id_assoc, Iso.refl_hom, Category.comp_id])
      (by simp only [mappedInitialPageInfinityGradedObstructionShortComplex,
        Iso.refl_hom, Category.id_comp, Category.comp_id])
  exact ShortComplex.shortExact_of_iso iso
    (K.dualResolutionInitialPageInfinityObstructionShortComplex_shortExact p q)

/-- The first object is the genuine physical product-total image grade. -/
theorem mappedInitialPageInfinityGradedObstructionShortComplex_X₁ (p q : ℤ) :
    (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).X₁ =
      (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailHomologyGraded p (p + q) := rfl

/-- The middle object is the genuine infinity page of the unflipped mapped CE sequence. -/
theorem mappedInitialPageInfinityGradedObstructionShortComplex_X₂ (p q : ℤ) :
    (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).X₂ =
      CategoryTheory.SpectralSequence.initialPageInfinity
        (F.op.mapBicomplexInt Q.bicomplex).dualResolutionTailSpectralSequence (p, q) := rfl

/-- The final object is the original adjacent obstruction for this actual CE model. -/
theorem mappedInitialPageInfinityGradedObstructionShortComplex_X₃ (p q : ℤ) :
    (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).X₃ =
      (F.op.mapBicomplexInt Q.bicomplex).
        dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel p (p + q) := rfl

/-- The actual CE image grade includes monically into the genuine native infinity page. -/
theorem mappedGradeToInfinity_mono (p q : ℤ) :
    Mono (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).f :=
  (mappedInitialPageInfinityGradedObstructionShortComplex_shortExact F Q p q).mono_f

/-- This particular actual CE grade-to-infinity map is invertible exactly
when its computed adjacent obstruction is zero. This is a characterization,
not an assumption or a refutation of another weak-convergence filtration. -/
theorem mappedGradeToInfinity_isIso_iff_adjacentKernel_isZero (p q : ℤ) :
    IsIso (mappedInitialPageInfinityGradedObstructionShortComplex F Q p q).f ↔
      IsZero ((F.op.mapBicomplexInt Q.bicomplex).
        dualResolutionFiniteQuotientMilnorAdjacentObstructionKernel p (p + q)) :=
  (mappedInitialPageInfinityGradedObstructionShortComplex_shortExact F Q p q).isIso_f_iff

end CategoryTheory.CartanEilenbergResolutionInt
