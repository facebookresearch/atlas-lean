/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Category.ModuleCat.SequentialFinsuppLimitCokernel
public import MathlibExt.Algebra.Homology.SequentialSplitCoefficientHomology
public import MathlibExt.Algebra.Homology.ZeroDifferentialFamilyMaps
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

/-!
# Actual unbounded coefficient-limit values of split zero-system families

An original module tower with literal adjacent sections gives its
all-integer zero-differential system complex. The existing split-bond
computation earns both native composed units, without a K-injective
replacement or global coefficient product-preservation hypothesis.

Native zero-family homology factors identify the original source and
target ordinary complexes with the original finitely supported limit
coefficient and coefficient-system limit. Under the two actual derived
unit computations, the fully localized comparison is exactly the original
native limit.post map. Its cohomology cokernel is consequently the actual
uniform-support obstruction quotient, through earned native maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialFinsuppZeroSystemValues

universe u

variable {R : Type u} [CommRing R]
  [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ℕᵒᵖ ⥤ ModuleCat.{u} R)]
  (A : ℕᵒᵖ ⥤ ModuleCat.{u} R)

abbrev F := ModuleCat.SequentialFinsuppCoefficient.functor R
abbrev complex := ZeroDifferentialFamily.complex (fun _ : ℤ => A)
abbrev H (q : ℤ) := HomologicalComplexUpToQuasiIso.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q

def leftSourceIso (q : ℤ) :
    (ExactLimitModelHomologyValues.leftComplex (F (R := R)) (complex A)).homology q ≅
      (F (R := R)).obj (limit A) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q).mapIso
      (ZeroDifferentialFamilyMaps.coefficientIso
        (ExactLimitNativeDerivedComparison.leftOrdinary (F (R := R))) (fun _ : ℤ => A)) ≪≫
    ZeroDifferentialFamily.homologyIso
      (fun _ : ℤ => (F (R := R)).obj (limit A)) q

def rightSourceIso (q : ℤ) :
    (ExactLimitModelHomologyValues.rightComplex (F (R := R)) (complex A)).homology q ≅
      limit (ModuleCat.SequentialFinsuppLimitComparison.mapped A) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q).mapIso
      (ZeroDifferentialFamilyMaps.coefficientIso
        (ExactLimitNativeDerivedComparison.rightOrdinary (F (R := R))) (fun _ : ℤ => A)) ≪≫
    ZeroDifferentialFamily.homologyIso
      (fun _ : ℤ => limit (ModuleCat.SequentialFinsuppLimitComparison.mapped A)) q

@[reassoc]
theorem source_value (q : ℤ) :
    homologyMap (((ExactLimitStrictCoefficientSquare.ordinary (F (R := R)))
        .mapHomologicalComplex (ComplexShape.up ℤ)).app (complex A)) q ≫
        (rightSourceIso A q).hom =
      (leftSourceIso A q).hom ≫ ModuleCat.SequentialFinsuppLimitComparison.comparison A := by
  have hc : ((ExactLimitStrictCoefficientSquare.ordinary (F (R := R)))
        .mapHomologicalComplex (ComplexShape.up ℤ)).app (complex A) ≫
        (ZeroDifferentialFamilyMaps.coefficientIso
          (ExactLimitNativeDerivedComparison.rightOrdinary (F (R := R))) (fun _ : ℤ => A)).hom =
      (ZeroDifferentialFamilyMaps.coefficientIso
          (ExactLimitNativeDerivedComparison.leftOrdinary (F (R := R))) (fun _ : ℤ => A)).hom ≫
        ZeroDifferentialFamily.map
          (fun _ : ℤ => ModuleCat.SequentialFinsuppLimitComparison.comparison A) := by
    ext i
    change ModuleCat.SequentialFinsuppLimitComparison.comparison A ≫ 𝟙 _ =
      𝟙 _ ≫ ModuleCat.SequentialFinsuppLimitComparison.comparison A
    simp only [Category.id_comp, Category.comp_id]
  dsimp only [leftSourceIso, rightSourceIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← homologyMap_comp_assoc, hc, homologyMap_comp]
  simp only [Category.assoc]
  rw [ZeroDifferentialFamilyMaps.homology_map]

variable (s : ∀ n : ℕ, A.obj (op n) ⟶ A.obj (op (n + 1)))
  (hs : ∀ n : ℕ, s n ≫ A.map (ModuleCat.SequentialPrefixModules.step n) = 𝟙 _)

def sections : SequentialDegreeSections (InverseSystemInjectiveModels.tower (complex A)) :=
  fun _ n => s n

theorem sections_id (q : ℤ) (n : ℕ) :
    sections A s q n ≫
      ((InverseSystemInjectiveModels.tower (complex A)).map (homOfLE (Nat.le_succ n)).op).f q = 𝟙 _ :=
  hs n

def leftValueIso (q : ℤ) :
    (H (R := R) q).obj ((UnboundedExactLimitCoefficientDescent.left (F (R := R))).obj
      (DerivedCategory.Q.obj (complex A))) ≅ (F (R := R)).obj (limit A) :=
  SequentialSplitCoefficientHomology.leftIso (F (R := R)) (complex A)
    (sections A s) (sections_id A s hs) q ≪≫ leftSourceIso A q

def rightValueIso (q : ℤ) :
    (H (R := R) q).obj ((UnboundedExactLimitCoefficientDescent.right (F (R := R))).obj
      (DerivedCategory.Q.obj (complex A))) ≅ limit (ModuleCat.SequentialFinsuppLimitComparison.mapped A) :=
  SequentialSplitCoefficientHomology.rightIso (F (R := R)) (complex A)
    (sections A s) (sections_id A s hs) q ≪≫ rightSourceIso A q

abbrev comparisonMap := (UnboundedExactLimitCoefficientDescent.comparison (F (R := R))).app
  (DerivedCategory.Q.obj (complex A))

@[reassoc]
theorem comparison_value (q : ℤ) :
    (H (R := R) q).map (comparisonMap A) ≫ (rightValueIso A s hs q).hom =
      (leftValueIso A s hs q).hom ≫ ModuleCat.SequentialFinsuppLimitComparison.comparison A := by
  dsimp only [leftValueIso, rightValueIso, Iso.trans_hom]
  rw [← Category.assoc, SequentialSplitCoefficientHomology.comparison_value]
  simp only [Category.assoc]
  rw [source_value]

/-- The actual cohomology cokernel is identified by the two independently
earned unit charts and the original native comparison equation. -/
def cokernelIso (q : ℤ) : cokernel ((H (R := R) q).map (comparisonMap A)) ≅
    cokernel (ModuleCat.SequentialFinsuppLimitComparison.comparison A) :=
  cokernel.mapIso _ _ (leftValueIso A s hs q) (rightValueIso A s hs q)
    (comparison_value A s hs q)

@[reassoc]
theorem cokernelIso_projection (q : ℤ) :
    cokernel.π ((H (R := R) q).map (comparisonMap A)) ≫ (cokernelIso A s hs q).hom =
      (rightValueIso A s hs q).hom ≫
        cokernel.π (ModuleCat.SequentialFinsuppLimitComparison.comparison A) := by
  simp only [cokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc]

variable {A} {B : ℕᵒᵖ ⥤ ModuleCat.{u} R}
  (t : ∀ n : ℕ, B.obj (op n) ⟶ B.obj (op (n + 1)))
  (ht : ∀ n : ℕ, t n ≫ B.map (ModuleCat.SequentialPrefixModules.step n) = 𝟙 _)

@[reassoc]
theorem rightSourceIso_naturality (a : A ⟶ B) (q : ℤ) :
    homologyMap (((ExactLimitNativeDerivedComparison.rightOrdinary (F (R := R)))
        .mapHomologicalComplex (ComplexShape.up ℤ)).map
          (ZeroDifferentialFamily.map (fun _ : ℤ => a))) q ≫ (rightSourceIso B q).hom =
      (rightSourceIso A q).hom ≫
        limMap (Functor.whiskerRight a (F (R := R))) := by
  dsimp only [rightSourceIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← homologyMap_comp_assoc, ZeroDifferentialFamilyMaps.coefficientIso_naturality,
    homologyMap_comp]
  simp only [Category.assoc]
  rw [ZeroDifferentialFamilyMaps.homology_map]

/-- Original derived system maps retain their actual coefficient-limit
values through the independently computed target native units. -/
@[reassoc]
theorem rightValueIso_naturality (a : A ⟶ B) (q : ℤ) :
    (H (R := R) q).map ((UnboundedExactLimitCoefficientDescent.right (F (R := R))).map
        (DerivedCategory.Q.map (ZeroDifferentialFamily.map (fun _ : ℤ => a)))) ≫
        (rightValueIso B t ht q).hom = (rightValueIso A s hs q).hom ≫
          limMap (Functor.whiskerRight a (F (R := R))) := by
  dsimp only [rightValueIso, Iso.trans_hom]
  rw [← Category.assoc, SequentialSplitCoefficientHomology.rightIso_naturality]
  simp only [Category.assoc]
  rw [rightSourceIso_naturality]

end CochainComplex.SequentialFinsuppZeroSystemValues
