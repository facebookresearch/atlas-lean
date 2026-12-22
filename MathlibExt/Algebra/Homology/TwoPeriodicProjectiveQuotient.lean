/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.TwoPeriodicProjectiveResolution

/-!
# Periodic resolutions with a specified quotient

An epimorphism q from P₀ which is exact after d₁₀ identifies its target
with the constructed native cokernel. Native uniqueness of cokernels
constructs this identification and retains q. The periodic resolution can
therefore resolve an existing quotient object with its given augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.TwoPeriodicComplexData

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (D : TwoPeriodicComplexData C) {Z : C}

/-- A specified exact epimorphic quotient is the native cokernel of d₁₀. -/
def quotientIso (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) : D.target ≅ Z :=
  (cokernelIsCokernel D.d₁₀).coconePointUniqueUpToIso h.gIsCokernel

/-- The constructed cokernel identification retains the given quotient map. -/
@[reassoc (attr := simp)]
theorem quotientIso_π (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    cokernel.π D.d₁₀ ≫ (D.quotientIso q w h).hom = q :=
  (cokernelIsCokernel D.d₁₀).comp_coconePointUniqueUpToIso_hom h.gIsCokernel
    WalkingParallelPair.one

/-- The inverse chart has the original cokernel projection as its readout. -/
@[reassoc (attr := simp)]
theorem quotientIso_inv (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    q ≫ (D.quotientIso q w h).inv = cokernel.π D.d₁₀ :=
  (cokernelIsCokernel D.d₁₀).comp_coconePointUniqueUpToIso_inv h.gIsCokernel
    WalkingParallelPair.one

/-- The chart is the native cokernel desc of q. -/
theorem quotientIso_hom (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    (D.quotientIso q w h).hom = cokernel.desc D.d₁₀ q w := by
  apply (cancel_epi (cokernel.π D.d₁₀)).1
  simp only [quotientIso_π, cokernel.π_desc]

/-- The existing quotient's augmentation, transported through the native cokernel chart. -/
def augmentationTo (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    D.complex ⟶ (ChainComplex.single₀ C).obj Z :=
  D.augmentation ≫ (ChainComplex.single₀ C).map (D.quotientIso q w h).hom

/-- The degree-zero augmentation is exactly the specified quotient map. -/
@[simp]
theorem augmentationTo_f_zero (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    (D.augmentationTo q w h).f 0 = D.termIsoZero.hom ≫ q := by
  simp only [augmentationTo, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
    D.augmentation_f_zero, augmentationZero, Category.assoc, D.quotientIso_π]

@[simp]
theorem augmentationTo_f_succ (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) (n : ℕ) :
    (D.augmentationTo q w h).f (n + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).eq_of_tgt _ _

/-- Transport of the constructed quasi-isomorphism retains the specified augmentation. -/
theorem augmentationTo_quasiIso (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) : QuasiIso (D.augmentationTo q w h) := by
  letI := D.augmentation_quasiIso h₀ h₁
  dsimp [augmentationTo]
  infer_instance

section Projective

variable [Projective D.P₀] [Projective D.P₁]

/-- The native projective resolution of the given quotient with its original augmentation. -/
def projectiveResolutionTo (h₀ : D.evenShortComplex.Exact) (h₁ : D.oddShortComplex.Exact)
    (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) : ProjectiveResolution Z where
  complex := D.complex
  projective n := D.complex_projective n
  hasHomology _ := inferInstance
  π := D.augmentationTo q w h
  quasiIso := D.augmentationTo_quasiIso h₀ h₁ q w h

@[simp]
theorem projectiveResolutionTo_complex (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    (D.projectiveResolutionTo h₀ h₁ q w h).complex = D.complex := rfl

@[simp]
theorem projectiveResolutionTo_π (h₀ : D.evenShortComplex.Exact)
    (h₁ : D.oddShortComplex.Exact) (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact) :
    (D.projectiveResolutionTo h₀ h₁ q w h).π = D.augmentationTo q w h := rfl

end Projective

namespace Hom

variable {D} {E : TwoPeriodicComplexData C} {Z' : C}

/-- Compatible specified quotients commute with the native cokernel map. -/
@[reassoc]
theorem targetMap_quotientIso (φ : Hom D E)
    (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact)
    (q' : E.P₀ ⟶ Z') (w' : E.d₁₀ ≫ q' = 0) [Epi q']
    (h' : (ShortComplex.mk E.d₁₀ q' w').Exact) (f : Z ⟶ Z')
    (hf : q ≫ f = φ.f₀ ≫ q') :
    φ.targetMap ≫ (E.quotientIso q' w' h').hom = (D.quotientIso q w h).hom ≫ f := by
  apply (cancel_epi (cokernel.π D.d₁₀)).1
  simp only [Hom.targetMap_π_assoc, quotientIso_π, Category.assoc]
  exact hf.symm

/-- The same concrete chain map commutes with the specified original quotient maps. -/
@[reassoc]
theorem complexMap_augmentationTo (φ : Hom D E)
    (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact)
    (q' : E.P₀ ⟶ Z') (w' : E.d₁₀ ≫ q' = 0) [Epi q']
    (h' : (ShortComplex.mk E.d₁₀ q' w').Exact) (f : Z ⟶ Z')
    (hf : q ≫ f = φ.f₀ ≫ q') :
    φ.complexMap ≫ E.augmentationTo q' w' h' =
      D.augmentationTo q w h ≫ (ChainComplex.single₀ C).map f := by
  rw [augmentationTo, ← Category.assoc, φ.complexMap_augmentation, Category.assoc,
    ← (ChainComplex.single₀ C).map_comp, φ.targetMap_quotientIso q w h q' w' h' f hf,
    (ChainComplex.single₀ C).map_comp, ← Category.assoc, augmentationTo]

section Projective

variable [Projective D.P₀] [Projective D.P₁] [Projective E.P₀] [Projective E.P₁]

/-- Compatible specified quotients give a native morphism of the constructed resolutions. -/
def projectiveResolutionToHom (φ : Hom D E)
    (hD₀ : D.evenShortComplex.Exact) (hD₁ : D.oddShortComplex.Exact)
    (hE₀ : E.evenShortComplex.Exact) (hE₁ : E.oddShortComplex.Exact)
    (q : D.P₀ ⟶ Z) (w : D.d₁₀ ≫ q = 0) [Epi q]
    (h : (ShortComplex.mk D.d₁₀ q w).Exact)
    (q' : E.P₀ ⟶ Z') (w' : E.d₁₀ ≫ q' = 0) [Epi q']
    (h' : (ShortComplex.mk E.d₁₀ q' w').Exact) (f : Z ⟶ Z')
    (hf : q ≫ f = φ.f₀ ≫ q') :
    ProjectiveResolution.Hom (D.projectiveResolutionTo hD₀ hD₁ q w h)
      (E.projectiveResolutionTo hE₀ hE₁ q' w' h') f where
  hom := φ.complexMap
  hom_f_zero_comp_π_f_zero := by
    have hπ := congrArg (fun ψ => ψ.f 0) (φ.complexMap_augmentationTo q w h q' w' h' f hf)
    simpa only [HomologicalComplex.comp_f, projectiveResolutionTo_π,
      ChainComplex.single₀_map_f_zero] using hπ

end Projective

end Hom
end CategoryTheory.TwoPeriodicComplexData
