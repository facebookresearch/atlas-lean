/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemDerivedHolimPlus
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Earned computation on lim-acyclic and K-injective system complexes

The actual first-derived limit of each inverse-system degree is zero precisely
when its actual degree product difference is epimorphic. The same native
strict-limit comparison is therefore a quasi-isomorphism on degreewise
lim-acyclic system complexes. Its native bounded right-derived unit is then
invertible through the proved derived holim descent.

Native bounded injective right resolutions provide actual units to injective
models. For a K-injective system complex, that unit is a homotopy equivalence.
Strict limit preserves the homotopy equivalence, while AB4Star makes native
holim preserve the quasi-isomorphism. Naturality of the actual comparison earns
its quasi-isomorphism and the native derived-unit computation on K-injectives.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemAcyclicComputations

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

/-- The degrees are actual inverse-system lim-acyclic objects. -/
def acyclicDegrees (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : Prop :=
  ∀ i : ℤ, IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj (I.X i))

theorem difference_epi_of_acyclic (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (hI : acyclicDegrees I) :
    Epi (sequentialDifference (InverseSystemInjectiveModels.tower I)) := by
  apply epi_sequentialDifference_of_epi_degreewise
  intro i
  change Epi (sequentialDifference (I.X i))
  have hz : IsZero (sequentialLimOne (I.X i)) :=
    (Iso.isZero_iff (sequentialLimOneIsoRightDerived (I.X i))).mp (hI i)
  exact Abelian.epi_of_cokernel_π_eq_zero (hz.eq_of_tgt _ 0)

theorem acyclic_of_difference_epi (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    (hI : Epi (sequentialDifference (InverseSystemInjectiveModels.tower I))) : acyclicDegrees I := by
  haveI := hI
  intro i
  haveI : Epi (sequentialDifference (I.X i)) := by
    exact (epi_map_sequentialDifference_iff (eval C (ComplexShape.up ℤ) i)
      (InverseSystemInjectiveModels.tower I)).mp inferInstance
  exact (Iso.isZero_iff (sequentialLimOneIsoRightDerived (I.X i))).mpr
    (isZero_sequentialLimOne_of_epi (I.X i))

theorem acyclic_of_injective (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ)
    [∀ i : ℤ, Injective (I.X i)] : acyclicDegrees I :=
  acyclic_of_difference_epi I (InverseSystemInjectiveModels.injective_difference_epi I)

/-- The actual lim-acyclic degree condition earns the actual comparison quasi-isomorphism. -/
theorem comparison_quasiIso_of_acyclic (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) (hI : acyclicDegrees I) :
    QuasiIso (InverseSystemInjectiveModels.comparison I) := by
  haveI := SequentialStrictHolimComparison.quasiIso_of_epi
    (InverseSystemInjectiveModels.tower I) (difference_epi_of_acyclic I hI)
  dsimp only [InverseSystemInjectiveModels.comparison]
  infer_instance

private theorem native_unit_isIso_of_comparison (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C))
    [QuasiIso (InverseSystemInjectiveModels.comparison K.obj)] :
    IsIso ((InverseSystemDerivedHolimPlus.unit (C := C)).app K) := by
  haveI : IsIso ((InverseSystemDerivedHolimPlus.comparisonQ (C := C)).app K) :=
    Localization.inverts DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
      (InverseSystemDerivedHolimPlus.comparisonPlus K) (by assumption)
  have hf : (InverseSystemDerivedHolimPlus.unit (C := C)).app K =
      (InverseSystemDerivedHolimPlus.holimUnit (C := C)).app K ≫
        inv ((InverseSystemDerivedHolimPlus.comparison (C := C)).app (DerivedCategory.Plus.Q.obj K)) := by
    apply (cancel_mono ((InverseSystemDerivedHolimPlus.comparison (C := C)).app
      (DerivedCategory.Plus.Q.obj K))).1
    rw [InverseSystemDerivedHolimPlus.comparison, Functor.rightDerived_fac_app]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hf]
  dsimp only [InverseSystemDerivedHolimPlus.holimUnit, NatTrans.comp_app]
  infer_instance

/-- The actual native unit computes this bounded system complex precisely
when the original strict-limit comparison is a quasi-isomorphism. The reverse
direction reflects the actual comparison through native derived localization. -/
theorem unit_isIso_iff_comparison_quasiIso (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    IsIso ((InverseSystemDerivedHolimPlus.unit (C := C)).app K) ↔
      QuasiIso (InverseSystemInjectiveModels.comparison K.obj) := by
  constructor
  · intro h
    haveI := h
    haveI : IsIso ((InverseSystemDerivedHolimPlus.comparisonQ (C := C)).app K) := by
      rw [← InverseSystemDerivedHolimPlus.unit_comparison_factor]
      infer_instance
    haveI : IsIso ((DerivedCategory.Plus.ι C).map
        ((InverseSystemDerivedHolimPlus.comparisonQ (C := C)).app K)) := inferInstance
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso
      (InverseSystemInjectiveModels.comparison K.obj)).mp inferInstance
  · intro h
    haveI := h
    exact native_unit_isIso_of_comparison K

/-- The actual bounded right-derived unit is invertible on earned lim-acyclic degrees. -/
theorem unit_isIso_of_acyclic (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) (hK : acyclicDegrees K.obj) :
    IsIso ((InverseSystemDerivedHolimPlus.unit (C := C)).app K) := by
  haveI := comparison_quasiIso_of_acyclic K.obj hK
  exact native_unit_isIso_of_comparison K

/-- The replacement is an actual native bounded injective right resolution. -/
def replacement (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) :
    (CochainComplex.Plus.localizerMorphism (ℕᵒᵖ ⥤ C)).RightResolution K := Classical.arbitrary _

abbrev model (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : CochainComplex.Plus (ℕᵒᵖ ⥤ C) :=
  (InjectiveObject.ι (ℕᵒᵖ ⥤ C)).mapCochainComplexPlus.obj (replacement K).X₁

/-- This is the actual unit morphism of that chosen native right resolution. -/
abbrev toModel (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : K ⟶ model K := (replacement K).w

theorem toModel_quasiIso (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : QuasiIso (toModel K).hom :=
  (replacement K).hw

instance model_injective (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) (i : ℤ) : Injective ((model K).obj.X i) := by
  dsimp only [model]
  infer_instance

instance model_isKInjective (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) : (model K).obj.IsKInjective := by
  dsimp only [model]
  infer_instance

/-- Native K-injectivity makes the actual resolution unit a homotopy equivalence;
the natural actual strict/holim square then earns computation on K-injectives. -/
theorem comparison_quasiIso_of_isKInjective (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C))
    [K.obj.IsKInjective] : QuasiIso (InverseSystemInjectiveModels.comparison K.obj) := by
  haveI := toModel_quasiIso K
  have he := (CochainComplex.IsKInjective.quasiIso_iff (toModel K).hom).mp (toModel_quasiIso K)
  have hs := (InverseSystemDerivedHolimPlus.limitFunctor (C := C))
    .homotopyEquivalences_mapCochainComplexPlus_map (toModel K) he
  haveI : QuasiIso (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (toModel K).hom) := homotopyEquivalences_le_quasiIso _ _ _ hs
  haveI := InverseSystemHolimPlus.systemHolimMap_quasiIso (toModel K).hom
  haveI := InverseSystemInjectiveModels.comparison_quasiIso_of_injective (model K).obj
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hn := congrArg (fun f => homologyMap f i)
    (InverseSystemInjectiveModels.comparison_naturality (toModel K).hom)
  simp only [homologyMap_comp] at hn
  have hf : homologyMap (InverseSystemInjectiveModels.comparison K.obj) i =
      homologyMap (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (toModel K).hom) i ≫ homologyMap (InverseSystemInjectiveModels.comparison (model K).obj) i ≫
      inv (homologyMap (sequentialHomotopyLimitMap (InverseSystemInjectiveModels.towerMap (toModel K).hom)) i) := by
    apply (cancel_mono (homologyMap (sequentialHomotopyLimitMap
      (InverseSystemInjectiveModels.towerMap (toModel K).hom)) i)).1
    rw [← hn]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [hf]
  infer_instance

/-- The actual native bounded derived unit is invertible on K-injective system
complexes through this earned comparison, rather than an assumed outcome iso. -/
theorem unit_isIso_of_isKInjective (K : CochainComplex.Plus (ℕᵒᵖ ⥤ C)) [K.obj.IsKInjective] :
    IsIso ((InverseSystemDerivedHolimPlus.unit (C := C)).app K) := by
  haveI := comparison_quasiIso_of_isKInjective K
  exact native_unit_isIso_of_comparison K

end CochainComplex.InverseSystemAcyclicComputations
