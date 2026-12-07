/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialNativeDerivedHolim
public import MathlibExt.Algebra.Homology.SequentialResolutionConnecting

/-!
# Actual resolution-limit homology and native degree-zero tower holim

The original Milnor realization identifies R¹lim with H¹ of the actual limit
of an injective-resolution tower. The original native shifted-cone comparison
identifies H¹ of the degree-zero tower holim with the same actual R¹lim.
Their composite compares these two actual homology objects.

The comparison is natural for actual augmentation-compatible resolution
cochain lifts and native tower holim maps. Under exact coefficients, the
constructed resolution-homology coefficient map agrees with the actual native
holim coefficient H¹ map. Every coordinate isomorphism is earned by the
existing Milnor or shifted-cone construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.InverseTower HomologicalComplex Opposite

namespace CochainComplex.SequentialResolutionNativeHolim

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)] [HasCountableProducts (CochainComplex C ℤ)]

/-- The comparison of actual H¹ objects uses only the earned Milnor realization
and the original native shifted-cone comparison. -/
def iso {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    SequentialResolutionConnecting.homology I ≅ (NativeSequentialHolimOne.object A).homology 1 :=
  (SequentialResolutionConnecting.realization I).symm ≪≫
    (SequentialNativeDerivedHolim.iso A).symm

/-- Reading the holim side recovers the inverse actual Milnor realization. -/
@[reassoc]
theorem iso_read {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A) :
    (iso I).hom ≫ (SequentialNativeDerivedHolim.iso A).hom =
      (SequentialResolutionConnecting.realization I).inv := by
  rw [iso, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual homology map of any augmentation-compatible resolution lift
agrees with the actual native holim map under the earned comparison. -/
@[reassoc]
theorem iso_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B)
    (I : InjectiveResolution A) (J : InjectiveResolution B)
    (φ : I.cocomplex ⟶ J.cocomplex) (hφ : I.ι.f 0 ≫ φ.f 0 = a ≫ J.ι.f 0) :
    homologyMap (limMap (resolutionTowerMap φ)) 1 ≫ (iso J).hom =
      (iso I).hom ≫ homologyMap (NativeSequentialHolimOne.map a) 1 := by
  apply (cancel_mono (SequentialNativeDerivedHolim.iso B).hom).1
  rw [Category.assoc, iso_read, Category.assoc,
    SequentialNativeDerivedHolim.iso_naturality, iso_read_assoc]
  exact SequentialDerivedMilnor.resolutionRealizationIso_inv_naturality a I J φ hφ

/-- The actual functor of chosen resolution-limit H¹ is naturally isomorphic
to the functor whose maps are native tower holim homology maps. -/
def chosenNatIso : SequentialResolutionConnecting.chosenHomologyFunctor (C := C) ≅
    SequentialNativeDerivedHolim.functor (C := C) :=
  (SequentialResolutionConnecting.chosenRealizationNatIso (C := C)).symm ≪≫
    (SequentialNativeDerivedHolim.natIso (C := C)).symm

/-- The actual native descent between chosen resolutions agrees with the
actual native holim map, without a selected output-map hypothesis. -/
@[reassoc]
theorem chosenMap_naturality {A B : ℕᵒᵖ ⥤ C} (a : A ⟶ B) :
    SequentialResolutionConnecting.chosenMap a ≫ (iso (injectiveResolution B)).hom =
      (iso (injectiveResolution A)).hom ≫ homologyMap (NativeSequentialHolimOne.map a) 1 :=
  iso_naturality a (injectiveResolution A) (injectiveResolution B)
    (InjectiveResolution.desc a (injectiveResolution B) (injectiveResolution A))
    (InjectiveResolution.desc_commutes_zero a (injectiveResolution B) (injectiveResolution A))

/-- The two constructed connecting maps agree in these actual homology objects. -/
@[reassoc]
theorem connecting_agreement (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
    (I : InjectiveResolution S.X₁) :
    SequentialResolutionConnecting.connecting S hS I ≫ (iso I).hom =
      SequentialHolimRightDerived.connecting S hS := by
  change (SequentialConnecting.connecting S hS ≫
    (SequentialResolutionConnecting.realization I).hom) ≫
      ((SequentialResolutionConnecting.realization I).inv ≫
        (SequentialNativeDerivedHolim.iso S.X₁).inv) = _
  have hi := (SequentialResolutionConnecting.realization I).hom_inv_id
  calc
    _ = SequentialConnecting.connecting S hS ≫
        ((SequentialResolutionConnecting.realization I).hom ≫
          (SequentialResolutionConnecting.realization I).inv) ≫
            (SequentialNativeDerivedHolim.iso S.X₁).inv := by simp only [Category.assoc]
    _ = _ := by rw [hi, Category.id_comp]; rfl

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)] [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The constructed coefficient map on actual resolution-limit H¹ agrees
with the actual native holim coefficient H¹ map under the two earned comparisons. -/
@[reassoc]
theorem coefficientMap_agreement {A : ℕᵒᵖ ⥤ C} (I : InjectiveResolution A)
    (J : InjectiveResolution (A ⋙ F)) :
    F.map (iso I).hom ≫ NativeSequentialHolimOne.coefficientHomologyMap F A =
      SequentialResolutionConnecting.coefficientComparison F I J ≫ (iso J).hom := by
  apply (cancel_mono (SequentialNativeDerivedHolim.iso (A ⋙ F)).hom).1
  calc
    _ = F.map ((iso I).hom ≫ (SequentialNativeDerivedHolim.iso A).hom) ≫
        SequentialCoefficient.comparison F A := by
      rw [Category.assoc, SequentialNativeDerivedHolim.coefficientMap_agreement,
        ← Category.assoc, ← F.map_comp]
    _ = F.map (SequentialResolutionConnecting.realization I).inv ≫
        SequentialCoefficient.comparison F A := by rw [iso_read]
    _ = _ := by
      rw [Category.assoc, iso_read, SequentialResolutionConnecting.coefficientComparison]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Coefficients

end CochainComplex.SequentialResolutionNativeHolim
