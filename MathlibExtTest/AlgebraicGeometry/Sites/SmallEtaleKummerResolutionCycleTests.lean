/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.AlgebraicGeometry.Sites.SmallEtaleKummerUnitBoundaryTests
import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSectionCycles
import Mathlib.CategoryTheory.Abelian.Injective.Ext

/-!
# A closed injective-resolution representative of the real Kummer boundary

Use the actual complex-unit squaring sequence and invariant minus-one section from the
shared real small-etale fixture. Extend the kernel's resolution coaugmentation across the
middle sheaf by injectivity, and descend its negative differential through the cokernel.
Precomposing this quotient map with the integral-sheaf morphism of minus one gives a closed
degree-one map before any Ext or derived-section comparison is applied.

The negative sign is the native Ext convention: in degree one,
(-g) ≫ beta = j ≫ d₀. The resulting Ext class is the nonzero Kummer boundary. Both the
size-aware and canonical section comparisons retain its independently constructed cycle.
Fields lie in universe zero and the actual coefficient sheaves in universe one.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections
open CochainComplex.HomComplex
open MathlibExtTest.SmallEtaleKummerUnitBoundary

namespace MathlibExtTest.SmallEtaleKummerResolutionCycle

private abbrev Y := Spec (.of ℝ)
private abbrev C := Sheaf Y.smallEtaleTopology AddCommGrpCat.{1}
private abbrev S : ShortComplex C := realUnitKummerSequence
private abbrev hS : S.ShortExact := realUnitKummerSequence_shortExact
private abbrev I : InjectiveResolution S.X₁ := injectiveResolution S.X₁
private abbrev α : integralSheaf.{0, 1} Y ⟶ S.X₃ := realUnitMinusOneIntegralMap

private instance : Mono S.f := hS.mono_f
private instance : Epi S.g := hS.epi_g
private instance : HasDerivedCategory.{2} C := HasDerivedCategory.standard C

private abbrev d₀ := I.cocomplex.d 0 1
private abbrev d₁ := I.cocomplex.d 1 2
private abbrev j : S.X₂ ⟶ I.cocomplex.X 0 := Injective.factorThru (I.ι.f 0) S.f

private lemma extension_condition : S.f ≫ j = I.ι.f 0 :=
  Injective.comp_factorThru (I.ι.f 0) S.f

private lemma quotient_condition : S.f ≫ -(j ≫ d₀) = 0 := by
  rw [Preadditive.comp_neg, ← Category.assoc, extension_condition,
    I.ι_f_zero_comp_complex_d, neg_zero]

private def β : S.X₃ ⟶ I.cocomplex.X 1 :=
  hS.gIsCokernel.desc (CokernelCofork.ofπ (-(j ≫ d₀)) quotient_condition)

private lemma quotient_factor : S.g ≫ β = -(j ≫ d₀) :=
  hS.gIsCokernel.fac (CokernelCofork.ofπ (-(j ≫ d₀)) quotient_condition)
    WalkingParallelPair.one

private lemma quotient_cycle : β ≫ d₁ = 0 := by
  apply (cancel_epi S.g).mp
  calc
    S.g ≫ (β ≫ d₁) = (S.g ≫ β) ≫ d₁ := (Category.assoc _ _ _).symm
    _ = -((j ≫ d₀) ≫ d₁) := by rw [quotient_factor, Preadditive.neg_comp]
    _ = 0 := by
      simp only [d₀, d₁, Category.assoc, HomologicalComplex.d_comp_d,
        Category.comp_zero, neg_zero]
    _ = S.g ≫ 0 := (Category.comp_zero _).symm

private abbrev representative : integralSheaf.{0, 1} Y ⟶ I.cocomplex.X 1 := α ≫ β
private lemma representative_cycle : representative ≫ d₁ = 0 := by
  rw [Category.assoc, quotient_cycle, Category.comp_zero]

/- Normalize the actual coaugmentation, rather than selecting a degree-zero Ext class and
then choosing a cocycle for it. The singleton cocycle is the coaugmentation's shifted map. -/
private lemma coaugmentation_class :
    I.extMk.{1, 1, 2} (I.ι.f 0) 1 rfl I.ι_f_zero_comp_complex_d = Ext.mk₀ (𝟙 S.X₁) := by
  let f := I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv
  have hf : f ≫ I.cochainComplex.d 0 1 = 0 := by
    rw [I.cochainComplex_d 0 1 0 1 rfl rfl]
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, I.ι_f_zero_comp_complex_d, Category.zero_comp]
  have hz : Cocycle.fromSingleMk f (zero_add (0 : ℤ)) 1 rfl hf =
      Cocycle.equivHomShift (ShiftedHom.mk₀ (0 : ℤ) rfl I.ι') := by
    have hcoord : (I.cochainComplex.shiftFunctorObjXIso (0 : ℤ) 0 0 rfl).hom =
        𝟙 (I.cochainComplex.X 0) := rfl
    have hzero :
        ((CategoryTheory.shiftFunctorZero' (CochainComplex C ℤ) (0 : ℤ) rfl).inv.app
          I.cochainComplex).f 0 = 𝟙 (I.cochainComplex.X 0) := by
      simp [CategoryTheory.shiftFunctorZero', CochainComplex.shiftFunctorZero_inv_app_f]
    apply Cocycle.ext
    apply (Cochain.fromSingleEquiv (zero_add (0 : ℤ))).injective
    rw [Cochain.fromSingleEquiv_fromSingleMk]
    simp [f, Cochain.fromSingleEquiv, Cocycle.equivHomShift_apply,
      Cochain.rightUnshift_v _ 0 rfl 0 0 rfl 0 rfl, ShiftedHom.mk₀,
      hzero, hcoord, I.ι'_f_zero, Category.assoc]
  dsimp only [f] at hz
  ext
  rw [I.extMk_hom]
  simp only [Ext.mk₀_hom, Functor.map_id, hz, AddEquiv.symm_apply_apply,
    ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp_mk₀,
    DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
    Category.id_comp, Category.comp_id, IsIso.hom_inv_id]

private lemma signed_quotient_factor :
    Int.negOnePow (1 : ℤ) • S.g ≫ β = j ≫ d₀ := by
  have hp : Int.negOnePow (1 : ℤ) = (-1 : ℤˣ) := by decide
  simpa [hp, Units.smul_def, Preadditive.neg_comp] using congrArg Neg.neg quotient_factor

private lemma quotient_extClass : I.extMk.{1, 1, 2} β 2 rfl quotient_cycle = hS.extClass := by
  have h := I.extClass_comp_extMk hS (I.ι.f 0) j extension_condition 1 rfl
    β signed_quotient_factor 2 rfl
  rw [coaugmentation_class] at h
  simpa using h.symm

private def extensionClass : Sheaf.H S.X₁ 1 :=
  I.extMk.{1, 1, 2} representative 2 rfl representative_cycle

private lemma extensionClass_boundary : extensionClass = realUnitKummerBoundary := by
  have h := I.mk₀_comp_extMk β 2 rfl quotient_cycle α
  rw [quotient_extClass] at h
  change extensionClass = smallEtaleConnectingMap.{0, 1} hS 0 (Ext.mk₀ α)
  exact h.symm.trans ((smallEtaleConnectingMap_apply.{0, 1} hS 0 (Ext.mk₀ α)).symm)

private lemma extensionClass_nonzero : extensionClass ≠ 0 := by
  intro h
  exact realUnitKummerBoundary_nonzero (extensionClass_boundary.symm.trans h)

private abbrev sectionComplex :=
  ((Γ.{0, 1} Y).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
private def sectionCycle : (sectionComplex.sc 1).g.hom.ker :=
  OriginalGammaBridge.sectionsCycle.{0, 1} Y S.X₁ 1 representative representative_cycle
private def derivedClass : ((Γ.{0, 1} Y).rightDerived 1).obj S.X₁ :=
  OriginalGammaBridge.cycleClass.{0, 1} Y S.X₁ 1 representative representative_cycle

private lemma comparison_value :
    OriginalGammaBridge.originalComparison.{0, 1} Y S.X₁ 1 extensionClass = derivedClass :=
  OriginalGammaBridge.originalComparison_extMk.{0, 1} Y S.X₁ 1
    representative representative_cycle

private lemma derivedClass_nonzero : derivedClass ≠ 0 := by
  intro h
  let e := OriginalGammaBridge.originalComparison.{0, 1} Y S.X₁ 1
  have hx : extensionClass = 0 :=
    e.injective ((comparison_value.trans h).trans e.map_zero.symm)
  exact extensionClass_nonzero hx

/-- The actual kernel coaugmentation extends over the middle Kummer sheaf. -/
example : S.f ≫ j = I.ι.f 0 := extension_condition

/-- The descended map has the negative differential prescribed by the native Ext sign. -/
example : S.g ≫ β = -(j ≫ d₀) := quotient_factor

/-- The minus-one integral map gives a genuine closed degree-one resolution representative. -/
example : representative ≫ I.cocomplex.d 1 2 = 0 := representative_cycle

/-- The constructed Ext class is the actual nonzero Kummer connecting class. -/
example : extensionClass = realUnitKummerBoundary ∧ extensionClass ≠ 0 :=
  ⟨extensionClass_boundary, extensionClass_nonzero⟩

/-- The representative itself is nonzero, detected by its actual extension class. -/
example : representative ≠ 0 := by
  intro h
  have hz : extensionClass = 0 := by
    change I.extMk representative 2 rfl representative_cycle = 0
    rw [h, I.extMk_zero]
  exact extensionClass_nonzero hz

/-- The section cycle is formed by evaluating the integral generator of the closed map. -/
example : sectionCycle.val = integralHomSections.{0, 1} Y _ representative := rfl

/-- The size-aware comparison preserves the independently constructed section-cycle class. -/
example : OriginalGammaBridge.originalComparison.{0, 1} Y S.X₁ 1 extensionClass =
    derivedClass := comparison_value

/-- The canonical long-exact-sequence comparison has the same nonzero derived class. -/
example : CanonicalLongExactSequence.canonicalEquiv.{0, 1} Y S.X₁ 1 extensionClass =
    derivedClass ∧ derivedClass ≠ 0 :=
  ⟨OriginalGammaBridge.canonicalEquiv_extMk_positive.{0, 1} Y S.X₁ 0
    representative representative_cycle, derivedClass_nonzero⟩

/-- The lifted comparison retains the class while preserving the coefficient universe. -/
example :
    letI : HasExt.{1} C := OriginalGammaBridge.largeExt.{0, 1} Y
    ((OriginalGammaBridge.largeComparisonIso.{0, 1} Y 1).app S.X₁).hom
      (I.extMk.{1, 1, 2} representative 2 rfl representative_cycle) =
        (ULift.up derivedClass : AddCommGrpCat.uliftFunctor.{1, 1}.obj
          (((Γ.{0, 1} Y).rightDerived 1).obj S.X₁)) :=
  OriginalGammaBridge.largeComparison_extMk.{0, 1} Y S.X₁ 1
    representative representative_cycle

end MathlibExtTest.SmallEtaleKummerResolutionCycle

end
