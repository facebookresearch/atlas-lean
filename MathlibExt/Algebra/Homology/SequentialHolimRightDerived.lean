/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimitSingle
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialConnectingCoefficients

/-!
# Degree-zero tower holim and the actual first derived limit

The native shifted cone of a degree-zero tower has H⁰ equal to the kernel of
the original product difference and H¹ equal to its cokernel. Composing those
constructed comparisons with the chosen inverse limit and the proved derived
limit identification gives H⁰ = lim and H¹ = R¹lim. No epimorphy of the tower
transitions or of its product difference is assumed.

The connecting map of a short exact inverse system can consequently be read
in the actual degree-one holim cohomology of its kernel tower. Naturality is
stated through the literal derived-limit reading maps, retaining both the native
snake map and the native shifted cone. No abstract model isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialHolimRightDerived

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]
  [HasCountableProducts (CochainComplex C ℤ)]

/-- The actual degree-zero tower, with the existing single-degree functor. -/
abbrev complexTower (A : ℕᵒᵖ ⥤ C) := degreeZeroTower A

/-- The actual native shifted-cone homotopy limit of that tower. -/
abbrev holim (A : ℕᵒᵖ ⥤ C) : CochainComplex C ℤ :=
  sequentialHomotopyLimit (complexTower A)

/-- The degree-zero comparison uses the actual difference kernel and inverse limit. -/
def homologyZeroIso (A : ℕᵒᵖ ⥤ C) : (holim A).homology 0 ≅ limit A :=
  degreeZeroTowerHolimHomologyZeroIso A ≪≫ (sequentialLimitKernelIso A).symm

/-- The degree-one comparison uses the actual native cokernel and injectively
computed first right-derived inverse limit. -/
def homologyOneIso (A : ℕᵒᵖ ⥤ C) :
    (holim A).homology 1 ≅ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj A :=
  degreeZeroTowerHolimHomologyOneIso A ≪≫ (sequentialLimOneIsoRightDerived A).symm

/-- The comparison to the existing concrete difference cokernel is unchanged. -/
@[reassoc]
theorem homologyOneIso_concrete (A : ℕᵒᵖ ⥤ C) :
    (homologyOneIso A).hom ≫ (sequentialLimOneIsoRightDerived A).hom =
      (degreeZeroTowerHolimHomologyOneIso A).hom := by
  rw [homologyOneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Read the actual native connecting map in the actual kernel-tower holim. -/
def connecting (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    limit S.X₃ ⟶ (holim S.X₁).homology 1 :=
  SequentialConnecting.connecting S hS ≫ (homologyOneIso S.X₁).inv

/-- Reading this cohomology map recovers precisely the native derived-limit
connecting map of the supplied system. -/
@[reassoc, simp]
theorem connecting_read (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    connecting S hS ≫ (homologyOneIso S.X₁).hom =
      SequentialConnecting.connecting S hS := by
  rw [connecting, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The connecting class vanishes on every actual compatible lift in the middle tower. -/
theorem limitMap_connecting_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    limMap S.g ≫ connecting S hS = 0 := by
  rw [connecting, ← Category.assoc, SequentialConnecting.limitMap_connecting_zero,
    CategoryTheory.Limits.zero_comp]

/-- The actual derived reading of the holim connecting maps is natural for
compatible short exact inverse systems. -/
@[reassoc]
theorem connecting_read_naturality {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    connecting S hS ≫ (homologyOneIso S.X₁).hom ≫
        ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map φ.τ₁ =
      limMap φ.τ₃ ≫ connecting T hT ≫ (homologyOneIso T.X₁).hom := by
  rw [connecting_read_assoc, connecting_read]
  exact SequentialConnecting.connecting_naturality φ hS hT

/-- The image in the middle tower is zero after the actual derived reading. -/
theorem connecting_read_middle_zero (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    connecting S hS ≫ (homologyOneIso S.X₁).hom ≫
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map S.f = 0 := by
  rw [connecting_read_assoc, SequentialConnecting.connecting_rightDerivedMap_zero]

/-- A zero connecting map in holim coordinates is equivalent to a zero actual
derived-limit connecting map. -/
theorem connecting_zero_iff (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    connecting S hS = 0 ↔ SequentialConnecting.connecting S hS = 0 := by
  constructor
  · intro h
    have ht := connecting_read S hS
    rw [h, CategoryTheory.Limits.zero_comp] at ht
    exact ht.symm
  · intro h
    rw [connecting, h, CategoryTheory.Limits.zero_comp]

section Coefficients

variable {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ D)]
  [HasCountableProducts (CochainComplex D ℤ)]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The coefficient square is earned after the literal actual cohomology-to-derived
reading maps. It assumes no equality with an unproved model map. -/
@[reassoc]
theorem connecting_coefficient_read (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact) :
    F.map (connecting S hS ≫ (homologyOneIso S.X₁).hom) ≫
        SequentialCoefficient.comparison F S.X₁ =
      SequentialConnectingCoefficients.limitMap F S.X₃ ≫
        connecting (SequentialConnectingCoefficients.mappedSystem F S)
          (SequentialConnectingCoefficients.mappedSystem_shortExact F S hS) ≫
        (homologyOneIso (S.X₁ ⋙ F)).hom := by
  simpa only [connecting_read] using
    SequentialConnectingCoefficients.connecting_comparison F S hS

/-- The mixed sequence/coefficient naturality square uses the original source
row map and the actual mapped kernel derived map. -/
@[reassoc]
theorem connecting_sequence_coefficient_read {S T : ShortComplex (ℕᵒᵖ ⥤ C)}
    (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact) :
    F.map (connecting S hS ≫ (homologyOneIso S.X₁).hom) ≫
        F.map (SequentialCoefficient.derivedOne.map φ.τ₁) ≫
        SequentialCoefficient.comparison F T.X₁ =
      SequentialConnectingCoefficients.limitMap F S.X₃ ≫
        limMap (Functor.whiskerRight φ.τ₃ F) ≫
        connecting (SequentialConnectingCoefficients.mappedSystem F T)
          (SequentialConnectingCoefficients.mappedSystem_shortExact F T hT) ≫
        (homologyOneIso (T.X₁ ⋙ F)).hom := by
  simpa only [connecting_read] using
    SequentialConnectingCoefficients.connecting_sequence_and_coefficient F φ hS hT

end Coefficients

end CochainComplex.SequentialHolimRightDerived
