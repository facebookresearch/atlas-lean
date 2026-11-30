/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicGeometry.Sites.FieldDerivedSectionsInvariants
public import MathlibExt.FieldTheory.Galois.UnitsContinuousModule
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero derived global sections with Galois unit coefficients

The complex unit `2` is fixed by every real-field automorphism, while the ambient coefficient
action is nontrivial on `I`. The fixed unit defines an actual constant global section of the
invariant inverse sheaf. Its canonical degree-zero derived section decodes through the
derived-section comparison and the specified counit to that same unit.

Squaring coefficients is a genuine additive endomorphism of the unit module. The induced
degree-zero map decodes to `4`; both derived classes are nonzero. Coefficients lie in universe
one while the real and complex fields lie in zero. The classes are produced by the native
map to the zeroth derived functor, rather than selected using a comparison inverse.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.DerivedSections

namespace MathlibExtTest.FieldDerivedGlobalUnit

private instance : Algebra.IsQuadraticExtension ℝ ℂ where
  toFree := inferInstance
  finrank_eq_two' := Complex.finrank_real_complex
private instance : IsGalois ℝ ℂ := inferInstance
private instance : IsSepClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩

private abbrev M := GaloisUnits.moduleObj.{0, 0, 1} ℝ ℂ
private def unit2 : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)
private def x2 : DiscreteAbelianAction.underlying M :=
  GaloisUnits.up.{0, 0, 1} ℝ ℂ unit2
private def fixed2 : DiscreteAbelianAction.invariantsFunctor.obj M :=
  ⟨x2, fun g => by
    change g • x2 = x2
    apply ULift.ext
    apply Units.ext
    change g (2 : ℂ) = 2
    exact map_ofNat g 2⟩

private def xI : DiscreteAbelianAction.underlying M :=
  GaloisUnits.up.{0, 0, 1} ℝ ℂ (Units.mk0 Complex.I Complex.I_ne_zero)

example : Complex.conjAe • xI ≠ xI := by
  intro h
  have hi := congrArg (fun z => (GaloisUnits.down ℝ ℂ z).val.im) h
  change ((starRingEnd ℂ) Complex.I).im = Complex.I.im at hi
  rw [Complex.conj_I] at hi
  norm_num at hi

private abbrev F := fieldInvariantSkyscraperInverseSheaf.{0, 1} ℝ ℂ
private abbrev T := fieldGeometricStalkGaloisFunctor.{0, 1} ℝ ℂ
private abbrev G := fieldInvariantFunctor.{0, 1} ℝ ℂ
private abbrev P := Sheaf.Γ (Spec (.of ℝ)).smallEtaleTopology AddCommGrpCat.{1}
private abbrev Q := F.obj M
private abbrev E := fieldSheafGaloisEquivalence.{0, 1} ℝ ℂ
private abbrev α := fieldGlobalSectionsInvariantsIso.{0, 1} ℝ ℂ
private abbrev e := fieldDerivedSectionsInvariantsIso.{0, 1} ℝ ℂ 0
private abbrev ε : T.obj Q ⟶ M := E.counitIso.hom.app M
private abbrev Iε : G.obj (T.obj Q) ⟶ DiscreteAbelianAction.invariantsFunctor.obj M :=
  DiscreteAbelianAction.invariantsFunctor.map ε
private def section2 : P.obj Q := fieldInvariantConstantGlobalSection.{0, 1} ℝ ℂ M fixed2
private def class2 : (P.rightDerived 0).obj Q := P.toRightDerivedZero.app Q section2
private abbrev decodeΓ : P.obj Q ⟶ DiscreteAbelianAction.invariantsFunctor.obj M :=
  α.hom.app Q ≫ Iε
private abbrev decode : (P.rightDerived 0).obj Q ⟶
    DiscreteAbelianAction.invariantsFunctor.obj M :=
  e.hom.app Q ≫ G.rightDerivedZeroIsoSelf.hom.app (T.obj Q) ≫ Iε

private lemma decode_section (s : P.obj Q) :
    decode (P.toRightDerivedZero.app Q s) = decodeΓ s := by
  have hz : P.toRightDerivedZero.app Q ≫ e.hom.app Q ≫
      G.rightDerivedZeroIsoSelf.hom.app (T.obj Q) = α.hom.app Q :=
    Functor.rightDerivedPrecompIsoOfIso_zero_section T G α Q
  have h := ConcreteCategory.congr_hom hz s
  simp only [ConcreteCategory.comp_apply] at h
  exact congrArg Iε h

private lemma decodeΓ_section2 : decodeΓ section2 = fixed2 :=
  fieldGlobalSectionsInvariants_counit_constant.{0, 1} ℝ ℂ M fixed2

private lemma decode_class2 : decode class2 = fixed2 :=
  (decode_section section2).trans decodeΓ_section2

example : (GaloisUnits.down ℝ ℂ (decodeΓ section2).val).val = (2 : ℂ) := by
  rw [decodeΓ_section2]
  rfl

example : (GaloisUnits.down ℝ ℂ (decode class2).val).val = (2 : ℂ) := by
  rw [decode_class2]
  rfl

example : class2 ≠ 0 := by
  intro h
  have hv : (GaloisUnits.down ℝ ℂ (decode class2).val).val = (2 : ℂ) := by
    rw [decode_class2]
    rfl
  rw [h, map_zero] at hv
  have hr := congrArg Complex.re hv
  change (1 : ℝ) = 2 at hr
  norm_num at hr

private def squareCoefficient : M ⟶ M :=
  DiscreteAbelianAction.ofAddHom
    ⟨(2 : ℕ) • AddMonoidHom.id _, fun g x => by
      change (2 : ℕ) • (g • x) = g • ((2 : ℕ) • x)
      simpa only [two_nsmul] using (smul_add g x x).symm⟩
private abbrev f : Q ⟶ Q := F.map squareCoefficient

private lemma decodeΓ_square :
    decodeΓ (P.map f section2) = DiscreteAbelianAction.invariantsFunctor.map
      squareCoefficient fixed2 := by
  have hN : P.map f ≫ α.hom.app Q = α.hom.app Q ≫ G.map (T.map f) :=
    α.hom.naturality f
  have hC : T.map f ≫ ε = ε ≫ squareCoefficient := E.counitIso.hom.naturality squareCoefficient
  have hI : G.map (T.map f) ≫ Iε = Iε ≫
      DiscreteAbelianAction.invariantsFunctor.map squareCoefficient := by
    have h := congrArg DiscreteAbelianAction.invariantsFunctor.map hC
    simpa only [Functor.map_comp] using h
  have hΓ : P.map f ≫ decodeΓ = decodeΓ ≫
      DiscreteAbelianAction.invariantsFunctor.map squareCoefficient :=
    (Category.assoc (P.map f) (α.hom.app Q) Iε).symm.trans
      ((congrArg (fun t => t ≫ Iε) hN).trans
        ((Category.assoc (α.hom.app Q) (G.map (T.map f)) Iε).trans
          ((congrArg (fun t => α.hom.app Q ≫ t) hI).trans
            (Category.assoc (α.hom.app Q) Iε
              (DiscreteAbelianAction.invariantsFunctor.map squareCoefficient)).symm)))
  have h := ConcreteCategory.congr_hom hΓ section2
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans (congrArg
    (DiscreteAbelianAction.invariantsFunctor.map squareCoefficient) decodeΓ_section2)

private lemma decode_derived_square :
    decode (((P.rightDerived 0).map f) class2) =
      DiscreteAbelianAction.invariantsFunctor.map squareCoefficient fixed2 := by
  have h := ConcreteCategory.congr_hom (P.toRightDerivedZero.naturality f) section2
  simp only [ConcreteCategory.comp_apply] at h
  have hm : ((P.rightDerived 0).map f) class2 =
      P.toRightDerivedZero.app Q (P.map f section2) := h.symm
  exact (congrArg decode hm).trans ((decode_section (P.map f section2)).trans decodeΓ_square)

private lemma decoded_square_value :
    (GaloisUnits.down ℝ ℂ (decode (((P.rightDerived 0).map f) class2)).val).val = (4 : ℂ) := by
  rw [decode_derived_square, DiscreteAbelianAction.invariantsFunctor_map_val]
  change (2 : ℂ) ^ 2 = 4
  norm_num

example :
    (GaloisUnits.down ℝ ℂ (decode (((P.rightDerived 0).map f) class2)).val).val = (4 : ℂ) :=
  decoded_square_value

example : ((P.rightDerived 0).map f) class2 ≠ 0 := by
  intro h
  have hv := decoded_square_value
  rw [h, map_zero] at hv
  have hr := congrArg Complex.re hv
  change (1 : ℝ) = 4 at hr
  norm_num at hr

example :
    e.hom.app Q ((P.rightDerived 0).map f class2) =
      (G.rightDerived 0).map (T.map f) (e.hom.app Q class2) := by
  have h := ConcreteCategory.congr_hom
    (fieldDerivedSectionsInvariantsIso_naturality.{0, 1} ℝ ℂ 0 f) class2
  simpa only [ConcreteCategory.comp_apply] using h

end MathlibExtTest.FieldDerivedGlobalUnit
