/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationIntervalGluing
import MathlibExtTest.Algebra.Homology.CochainComplex.SmartTruncationUnboundedPeriodic

/-!
# Nonzero chain-level gluing maps of an unbounded smart filtration

The retained periodic rational input has nonzero terms in every integer
degree. Its intervals `2 → 4`, `4 → 6` and `2 → 6` are actual smart-cut
transitions. In degree `3`, the upper-summand coordinate of the composite
of the two native gluing maps is the identity of `ℚ`.

Consequently this composite is nonzero as a cochain map. Its image in the
homotopy category is zero by the native distinguished triangle. The exact
quotient gluing sequence and the full cone/quotient spectral comparison use
Main's existing APIs. No bounded model replaces the original unbounded input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open SmartTruncationUnboundedPeriodic

namespace SmartTruncationIntervalGluingNonzero

local notation "Q" => ModuleCat.of ℚ ℚ
local notation "c" => ComplexShape.up ℤ

def h24 : (2 : ℤ) ≤ 4 := by omega
def h46 : (4 : ℤ) ≤ 6 := by omega

def lower : periodic.truncLE 2 ⟶ periodic.truncLE 4 :=
  periodic.smartTruncLETransition h24

def upper : periodic.truncLE 4 ⟶ periodic.truncLE 6 :=
  periodic.smartTruncLETransition h46

def nativeTriangle := CochainComplex.mappingConeCompTriangle lower upper

def gluing := periodic.smartIntervalGluingTriangle h24 h46

/-- The native cone map retains the upper endpoint map of its square. -/
@[reassoc]
private theorem native_inr_map
    {A B A' B' : CochainComplex (ModuleCat ℚ) ℤ}
    (f : A ⟶ B) (g : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (h : f ≫ b = a ≫ g) (n : ℤ) :
    (CochainComplex.mappingCone.inr f).f n ≫
        (CochainComplex.mappingCone.map f g a b h).f n =
      b.f n ≫ (CochainComplex.mappingCone.inr g).f n := by
  simp [CochainComplex.mappingCone.map]

/-- The composite has a nonzero degree-3 upper coordinate on the retained
raw source; this uses the actual noninvertible `4 → 6` transition. -/
theorem native_gluing_composite_coordinate :
    (upperChart 4 3 (by omega)).inv ≫
        (CochainComplex.mappingCone.inr lower).f 3 ≫
        nativeTriangle.mor₁.f 3 ≫ nativeTriangle.mor₂.f 3 ≫
        (CochainComplex.mappingCone.snd upper).v 3 3 (add_zero 3) ≫
        (upperChart 6 3 (by omega)).hom = 𝟙 Q := by
  unfold nativeTriangle
  simp only [CochainComplex.mappingConeCompTriangle_mor₁,
    CochainComplex.mappingConeCompTriangle_mor₂]
  rw [native_inr_map_assoc, native_inr_map_assoc]
  simp only [HomologicalComplex.id_f, Category.id_comp, Category.assoc,
    CochainComplex.mappingCone.inr_f_snd_v_assoc]
  exact transition_coordinate h46 3 (by omega)

/-- Normalizing the middle cone retains that literal chain-level composite. -/
theorem gluing_composite_nonzero : gluing.mor₁ ≫ gluing.mor₂ ≠ 0 := by
  intro hh
  have hnative : nativeTriangle.mor₁ ≫ nativeTriangle.mor₂ = 0 := by
    rw [← periodic.smartIntervalGluingTriangle_comp_eq_native h24 h46]
    exact hh
  have hdegree := congr_hom hnative 3
  have hzero :
      (upperChart 4 3 (by omega)).inv ≫
          (CochainComplex.mappingCone.inr lower).f 3 ≫
          nativeTriangle.mor₁.f 3 ≫ nativeTriangle.mor₂.f 3 ≫
          (CochainComplex.mappingCone.snd upper).v 3 3 (add_zero 3) ≫
          (upperChart 6 3 (by omega)).hom = 0 := by
    simp only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] at hdegree
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hdegree]
    simp only [zero_comp, comp_zero]
  rw [native_gluing_composite_coordinate] at hzero
  have hvalue := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) hzero
  norm_num at hvalue

/-- The same actual maps have zero composite after the native quotient to
the homotopy category, with no chain-map equality assumed. -/
theorem gluing_quotient_composite_zero :
    (HomotopyCategory.quotient (ModuleCat ℚ) c).map gluing.mor₁ ≫
      (HomotopyCategory.quotient (ModuleCat ℚ) c).map gluing.mor₂ = 0 :=
  periodic.smartIntervalGluingTriangle_quotient_comp_zero h24 h46

example : ¬ IsZero (periodic.X (-100)) := periodic_X_not_isZero _

example : ¬ IsZero (periodic.X 100) := periodic_X_not_isZero _

example : ¬ IsIso lower := transition_two_four_not_isIso

example : ¬ IsZero ((periodic.truncLE 4).X 3) :=
  upper_stage_nonzero 4 3 (by omega)

example : ¬ IsZero ((periodic.truncLE 6).X 5) :=
  upper_stage_nonzero 6 5 (by omega)

example :
    (upperChart 4 3 (by omega)).inv ≫
        (CochainComplex.mappingCone.inr lower).f 3 ≫
        nativeTriangle.mor₁.f 3 ≫ nativeTriangle.mor₂.f 3 ≫
        (CochainComplex.mappingCone.snd upper).v 3 3 (add_zero 3) ≫
        (upperChart 6 3 (by omega)).hom = 𝟙 Q :=
  native_gluing_composite_coordinate

example : gluing.mor₁ ≫ gluing.mor₂ ≠ 0 := gluing_composite_nonzero

example :
    (HomotopyCategory.quotient (ModuleCat ℚ) c).map gluing.mor₁ ≫
      (HomotopyCategory.quotient (ModuleCat ℚ) c).map gluing.mor₂ = 0 :=
  gluing_quotient_composite_zero

example :
    (HomotopyCategory.quotient (ModuleCat ℚ) c).mapTriangle.obj gluing ∈
      distTriang (HomotopyCategory (ModuleCat ℚ) c) :=
  periodic.smartIntervalGluingTriangle_distinguished h24 h46

example : (periodic.smartIntervalQuotientGluing h24 h46).ShortExact :=
  periodic.smartIntervalQuotientGluing_shortExact h24 h46

example :
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagram
        periodic.smartTruncLEFiltration
        (fun f => periodic.smartTruncLETransition_mono (leOfHom f)) ≅
      ((HomotopyCategory.spectralObjectMappingCone (ModuleCat ℚ)).precomp
        periodic.smartTruncLEFiltration).mapHomologicalFunctor
          (HomotopyCategory.homologyFunctor (ModuleCat ℚ) c 0) :=
  periodic.smartIntervalConeQuotientSpectralIso

end SmartTruncationIntervalGluingNonzero
