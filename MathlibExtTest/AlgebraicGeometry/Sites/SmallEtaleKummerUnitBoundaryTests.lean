/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleDerivedSections
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleLongExactSequenceSections
public import MathlibExt.AlgebraicGeometry.Sites.FieldModuleCohomologyCategory
public import MathlibExt.AlgebraicGeometry.Sites.FieldGlobalSectionsInvariants
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Linarith

/-!
# A nonzero unit boundary over the real small étale site

The lifted complex-unit Galois module has a surjective squaring endomorphism. Its kernel
sequence gives a short exact sequence of real small étale sheaves. The invariant unit `−1`
is an actual global section of the last sheaf, but no invariant complex unit squares to it.
Its degree-one section boundary is therefore nonzero.

Complex and real fields lie in universe zero, while the coefficient carrier lies in one.
The unit module, short exact sequence and global section are constructed before the boundary
class or any derived-section comparison is used.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.SmallEtaleKummerUnitBoundary

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : IsGalois ℝ ℂ := inferInstance
private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩

private abbrev G := Gal(ℂ/ℝ)
private abbrev C := FieldCohomologyModule.{0, 1} ℝ ℂ
private abbrev M : C := GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ
private abbrev U : C ⥤ AddCommGrpCat.{1} := DiscreteAbelianAction.forget G
private abbrev F := fieldInvariantSkyscraperInverseSheaf.{0, 1} ℝ ℂ
private abbrev Y := Spec (.of ℝ)

private def square : M ⟶ M := DiscreteAbelianAction.ofAddHom
  ⟨(2 : ℕ) • AddMonoidHom.id (DiscreteAbelianAction.underlying M), fun g z => by
    change 2 • (g • z) = g • (2 • z)
    simp only [two_nsmul, smul_add]⟩

private lemma square_apply (z : DiscreteAbelianAction.underlying M) :
    DiscreteAbelianAction.homToAdd square z = 2 • z := rfl

private lemma square_value (z : DiscreteAbelianAction.underlying M) :
    (GaloisUnits.down ℝ ℂ (DiscreteAbelianAction.homToAdd square z)).val =
      (GaloisUnits.down ℝ ℂ z).val ^ 2 := by
  rw [square_apply, two_nsmul]
  change ((GaloisUnits.down ℝ ℂ z) * (GaloisUnits.down ℝ ℂ z)).val = _
  simp only [Units.val_mul, pow_two]

private lemma square_surjective : Function.Surjective (DiscreteAbelianAction.homToAdd square) := by
  intro z
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (GaloisUnits.down ℝ ℂ z).val
    (by decide : 0 < (2 : ℕ))
  have ha0 : a ≠ 0 := by
    intro h
    have hz := ha
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hz
    exact (GaloisUnits.down ℝ ℂ z).ne_zero hz.symm
  let w : ℂˣ := Units.mk0 a ha0
  refine ⟨GaloisUnits.up.{0, 0, 1} ℝ ℂ w, ?_⟩
  apply ULift.ext
  apply Units.ext
  change (GaloisUnits.down ℝ ℂ
    (DiscreteAbelianAction.homToAdd square (GaloisUnits.up.{0, 0, 1} ℝ ℂ w))).val =
      (GaloisUnits.down ℝ ℂ z).val
  exact (square_value (GaloisUnits.up.{0, 0, 1} ℝ ℂ w)).trans ha

private instance square_epi : Epi square := by
  letI : Epi (U.map square) :=
    (AddCommGrpCat.epi_iff_surjective (U.map square)).mpr square_surjective
  exact U.epi_of_epi_map square

private abbrev moduleSequence := ShortComplex.kernelSequence square
private lemma moduleSequence_shortExact : moduleSequence.ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact square) inferInstance inferInstance
private abbrev sequence := moduleSequence.map F
private lemma sequence_shortExact : sequence.ShortExact := moduleSequence_shortExact.map_of_exact F
private abbrev Q := F.obj M
private abbrev T := fieldIdentityEtale ℝ

private def minusOne : DiscreteAbelianAction.underlying M :=
  GaloisUnits.up.{0, 0, 1} ℝ ℂ (-1 : ℂˣ)
private def fixedMinusOne : DiscreteAbelianAction.invariantsFunctor.obj M :=
  ⟨minusOne, fun g => by
    change g • minusOne = minusOne
    apply ULift.ext
    apply Units.ext
    change g (-1 : ℂ) = -1
    simp only [map_neg, map_one]⟩

private lemma invariant_square_not_minus_one (z : DiscreteAbelianAction.underlying M)
    (hfix : Complex.conjAe • z = z)
    (hsquare : DiscreteAbelianAction.homToAdd square z = minusOne) : False := by
  let a : ℂ := (GaloisUnits.down ℝ ℂ z).val
  have hc := congrArg (fun w => (GaloisUnits.down ℝ ℂ w).val) hfix
  change (starRingEnd ℂ) a = a at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  have hi0 : a.im = 0 := by linarith
  have hs := congrArg (fun w => (GaloisUnits.down ℝ ℂ w).val) hsquare
  have hp : a ^ 2 = (-1 : ℂ) := (square_value z).symm.trans hs
  have hr := congrArg Complex.re hp
  simp only [pow_two, Complex.mul_re, Complex.neg_re, Complex.one_re] at hr
  rw [hi0] at hr
  nlinarith [mul_self_nonneg a.re]

private abbrev terminalCoordinate := fieldTerminalFunctionsInvariantsEquiv.{0, 1} ℝ ℂ M
private def section : Q.obj.obj (op T) := terminalCoordinate.symm fixedMinusOne
private lemma section_coordinate : terminalCoordinate section = fixedMinusOne :=
  terminalCoordinate.apply_symm_apply fixedMinusOne

private lemma no_section_square :
    ¬ ∃ b : Q.obj.obj (op T), (F.map square).hom.app (op T) b = section := by
  rintro ⟨b, hb⟩
  let z := terminalCoordinate b
  have hn := fieldTerminalFunctionsInvariantsEquiv_naturality.{0, 1} ℝ ℂ square b
  have he : DiscreteAbelianAction.invariantsFunctor.map square z = fixedMinusOne :=
    hn.symm.trans ((congrArg terminalCoordinate hb).trans section_coordinate)
  have hs : DiscreteAbelianAction.homToAdd square z.val = minusOne := congrArg Subtype.val he
  exact invariant_square_not_minus_one z.val (z.property Complex.conjAe) hs

private def boundary : Sheaf.H sequence.X₁ 1 :=
  smallEtaleSectionBoundary.{0, 1} sequence_shortExact section
private lemma boundary_nonzero : boundary ≠ 0 := by
  intro h
  have hzero : smallEtaleSectionBoundary.{0, 1} sequence_shortExact section = 0 := h
  obtain ⟨b, hb⟩ := (smallEtaleSectionBoundary_zero_iff.{0, 1}
    sequence_shortExact section).mp hzero
  exact no_section_square ⟨b, hb⟩

private def integralMap : integralSheaf.{0, 1} Y ⟶ Q :=
  (integralHomTerminal.{0, 1} Y Q).symm section
private def h0Class : Sheaf.H Q 0 := Ext.mk₀ integralMap
private lemma h0_coordinate : smallEtaleH0Sections.{0, 1} Y Q h0Class = section := by
  have h := smallEtaleH0Sections_eq_integralHomTerminal.{0, 1} Y Q h0Class
  have hm : Ext.addEquiv₀ h0Class = integralMap :=
    (Ext.addEquiv₀ (X := integralSheaf.{0, 1} Y) (Y := Q)).apply_symm_apply integralMap
  exact h.trans ((congrArg (integralHomTerminal.{0, 1} Y Q) hm).trans
    ((integralHomTerminal.{0, 1} Y Q).apply_symm_apply section))
private lemma connecting_boundary :
    smallEtaleConnectingMap.{0, 1} sequence_shortExact 0 h0Class = boundary := by
  let e := smallEtaleH0Sections.{0, 1} Y Q
  have h : e.symm section = h0Class :=
    e.injective ((e.apply_symm_apply section).trans h0_coordinate.symm)
  change smallEtaleConnectingMap.{0, 1} sequence_shortExact 0 h0Class =
    smallEtaleConnectingMap.{0, 1} sequence_shortExact 0 (e.symm section)
  exact congrArg (smallEtaleConnectingMap.{0, 1} sequence_shortExact 0) h.symm

example : Function.Surjective (DiscreteAbelianAction.homToAdd square) := square_surjective
example : sequence.ShortExact := sequence_shortExact
example : terminalCoordinate section = fixedMinusOne := section_coordinate
example : ¬ ∃ b : Q.obj.obj (op T), (F.map square).hom.app (op T) b = section :=
  no_section_square
example : boundary ≠ 0 := boundary_nonzero
example : smallEtaleH0Sections.{0, 1} Y Q h0Class = section := h0_coordinate
example : smallEtaleConnectingMap.{0, 1} sequence_shortExact 0 h0Class =
    h0Class.comp sequence_shortExact.extClass rfl :=
  smallEtaleConnectingMap_apply.{0, 1} sequence_shortExact 0 h0Class
example : smallEtaleConnectingMap.{0, 1} sequence_shortExact 0 h0Class ≠ 0 := by
  intro h
  exact boundary_nonzero (connecting_boundary.symm.trans h)

@[expose] public section

/-- The actual real small-etale kernel sequence of complex-unit squaring, with lifted
coefficient universe one. Its field/Galois module and sheaf maps are the preceding unit model. -/
def realUnitKummerSequence :
    ShortComplex (Sheaf (Spec (.of ℝ)).smallEtaleTopology AddCommGrpCat.{1}) := sequence

/-- Complex-unit squaring is surjective, so its actual real small-etale kernel sequence is
short exact. The supplied data are the explicit squaring maps and the native kernel. -/
theorem realUnitKummerSequence_shortExact : realUnitKummerSequence.ShortExact :=
  sequence_shortExact

/-- The invariant unit minus one, represented as an actual terminal section in the real unit
sheaf. It is constructed before the cohomology comparison or connecting class. -/
def realUnitMinusOneSection :
    realUnitKummerSequence.X₃.obj.obj (op (fieldIdentityEtale ℝ)) := section

/-- The integral-sheaf morphism defined by the actual minus-one section through the free
integral sheaf's universal property. It precedes the Ext-zero constructor. -/
def realUnitMinusOneIntegralMap :
    integralSheaf.{0, 1} (Spec (.of ℝ)) ⟶ realUnitKummerSequence.X₃ := integralMap

/-- The canonical degree-one Kummer class obtained by Yoneda connecting the native Ext-zero
class of the actual minus-one integral-sheaf morphism. -/
def realUnitKummerBoundary : Sheaf.H realUnitKummerSequence.X₁ 1 :=
  smallEtaleConnectingMap.{0, 1} realUnitKummerSequence_shortExact 0
    (Ext.mk₀ realUnitMinusOneIntegralMap)

/-- The actual minus-one Kummer class is nonzero: an invariant complex unit cannot square to
minus one, so the global-section lifting criterion rules out a zero boundary. -/
theorem realUnitKummerBoundary_nonzero : realUnitKummerBoundary ≠ 0 := by
  intro h
  exact boundary_nonzero (connecting_boundary.symm.trans h)

end

end MathlibExtTest.SmallEtaleKummerUnitBoundary
