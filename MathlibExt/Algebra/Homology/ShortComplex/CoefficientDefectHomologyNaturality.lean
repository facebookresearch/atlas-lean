/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomology
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectMaps

/-!
# Noninvertible coefficient naturality of actual one-zero homology defects

Let C,D be abelian, F,G : C ⥤ D preserve zero morphisms, τ : F ⟶ G and
S : ShortComplex C be actually exact. Incoming-zero and outgoing-zero
sources have the constructed native coefficient-defect homology models.
Their coefficient maps intertwine the actual H(S.mapNatTrans τ), even when
neither functor preserves the source kernel or cokernel diagram.

The proof uses the native cycle/kernel and opcycle/cokernel comparison
characteristics, actual defect projections/inclusions and native homology
naturality. No global homology comparison or expected coefficient map is supplied.

Source: native cycle/opcycle naturality and actual coefficient-defect characteristics.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma kernelToCycles_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g) ≫
      ((S.map G).isoCyclesOfIsLimit (kernelIsKernel (S.map G).g)).hom =
      ((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        cyclesMap (S.mapNatTrans τ) := by
  apply (cancel_mono (S.map G).iCycles).1
  calc
    _ = kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃)
        (τ.naturality S.g) ≫ kernel.ι (G.map S.g) := by
      rw [Category.assoc, isoCyclesOfIsLimit_hom_iCycles]
    _ = kernel.ι (F.map S.g) ≫ τ.app S.X₂ := kernel.lift_ι _ _ _
    _ = (((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        (S.map F).iCycles) ≫ τ.app S.X₂ := by rw [isoCyclesOfIsLimit_hom_iCycles]
    _ = _ := by rw [Category.assoc, cyclesMap_i] <;> rfl

private lemma opcyclesToCokernel_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G) :
    opcyclesMap (S.mapNatTrans τ) ≫
      ((S.map G).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map G).f)).inv =
      ((S.map F).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map F).f)).inv ≫
        cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f) := by
  apply (cancel_epi (S.map F).pOpcycles).1
  calc
    _ = (τ.app S.X₂ ≫ (S.map G).pOpcycles) ≫
        ((S.map G).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map G).f)).inv := by
      rw [← Category.assoc, p_opcyclesMap] <;> rfl
    _ = τ.app S.X₂ ≫ cokernel.π (G.map S.f) := by
      rw [Category.assoc, pOpcycles_π_isoOpcyclesOfIsColimit_inv]
    _ = cokernel.π (F.map S.f) ≫
        cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂)
          (τ.naturality S.f) := (cokernel.π_desc _ _ _).symm
    _ = _ := by
      symm
      rw [← Category.assoc, pOpcycles_π_isoOpcyclesOfIsColimit_inv]

/-- **The actual incoming defect model intertwines noninvertible coefficient maps in homology.**

For C,D abelian, zero-preserving F,G, τ : F ⟶ G and actual S.Exact with S.f=0,
let iF,iG be the constructed native incoming defect homology models. Then
\[
 D_L(\tau)\,i_G.\mathrm{inv}=i_F.\mathrm{inv}\,H(S.\mathrm{mapNatTrans}\tau).
\]
The maps and homology objects are the actual native ones, with no preserved-diagram premise.

Source: actual defect quotient characteristics and native homologyπ_naturality. -/
lemma incomingCoefficientDefectHomologyIso_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) :
    incomingCoefficientDefectMap S τ ≫
      (incomingCoefficientDefectHomologyIso S G hS hf).inv =
      (incomingCoefficientDefectHomologyIso S F hS hf).inv ≫
        homologyMap (S.mapNatTrans τ) := by
  apply (cancel_epi (cokernel.π (kernelComparison S.g F))).1
  calc
    _ = (kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃)
        (τ.naturality S.g) ≫ cokernel.π (kernelComparison S.g G)) ≫
        (incomingCoefficientDefectHomologyIso S G hS hf).inv := by
      rw [← Category.assoc, incomingCoefficientDefectMap_π]
    _ = kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃)
        (τ.naturality S.g) ≫
        (((S.map G).isoCyclesOfIsLimit (kernelIsKernel (S.map G).g)).hom ≫
          (S.map G).homologyπ) := by
      rw [Category.assoc, incomingCoefficientDefectHomologyIso_π_inv]
    _ = (((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        cyclesMap (S.mapNatTrans τ)) ≫ (S.map G).homologyπ := by
      rw [← Category.assoc, kernelToCycles_coefficient_naturality]
    _ = ((S.map F).isoCyclesOfIsLimit (kernelIsKernel (S.map F).g)).hom ≫
        ((S.map F).homologyπ ≫ homologyMap (S.mapNatTrans τ)) := by
      rw [Category.assoc, ← homologyπ_naturality]
    _ = _ := by
      symm
      rw [← Category.assoc, incomingCoefficientDefectHomologyIso_π_inv, Category.assoc]

/-- **The actual outgoing defect model intertwines noninvertible coefficient maps in homology.**

For the same abelian categories and coefficients, with actual S.Exact and S.g=0,
the constructed outgoing defect models satisfy
\[
 H(S.\mathrm{mapNatTrans}\tau)\,i_G.\mathrm{hom}=i_F.\mathrm{hom}\,D_R(\tau).
\]
The proof retains the actual native defect kernel inclusion and homologyι.

Source: actual defect inclusion characteristics and native homologyι_naturality. -/
lemma outgoingCoefficientDefectHomologyIso_coefficient_naturality
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) :
    homologyMap (S.mapNatTrans τ) ≫
      (outgoingCoefficientDefectHomologyIso S G hS hg).hom =
      (outgoingCoefficientDefectHomologyIso S F hS hg).hom ≫
        outgoingCoefficientDefectMap S τ := by
  apply (cancel_mono (kernel.ι (cokernelComparison S.f G))).1
  calc
    _ = homologyMap (S.mapNatTrans τ) ≫
        ((S.map G).homologyι ≫
          ((S.map G).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map G).f)).inv) := by
      rw [Category.assoc, outgoingCoefficientDefectHomologyIso_hom_ι]
    _ = ((S.map F).homologyι ≫ opcyclesMap (S.mapNatTrans τ)) ≫
        ((S.map G).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map G).f)).inv := by
      rw [← Category.assoc, homologyι_naturality]
    _ = (S.map F).homologyι ≫
        (((S.map F).isoOpcyclesOfIsColimit (cokernelIsCokernel (S.map F).f)).inv ≫
          cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂)
            (τ.naturality S.f)) := by
      rw [Category.assoc, opcyclesToCokernel_coefficient_naturality]
    _ = ((outgoingCoefficientDefectHomologyIso S F hS hg).hom ≫
        kernel.ι (cokernelComparison S.f F)) ≫
        cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂)
          (τ.naturality S.f) := by
      rw [outgoingCoefficientDefectHomologyIso_hom_ι, Category.assoc]
    _ = (outgoingCoefficientDefectHomologyIso S F hS hg).hom ≫
        (outgoingCoefficientDefectMap S τ ≫ kernel.ι (cokernelComparison S.f G)) := by
      rw [Category.assoc, outgoingCoefficientDefectMap_ι]
    _ = _ := by rw [Category.assoc]

end CategoryTheory.ShortComplex

