/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ChainComplex.HomFixedCoefficientInjective
public import MathlibExt.Algebra.Homology.ChainComplex.HomFixedCoefficientNaturality
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Tactic.NormNum

/-!
# Fixed-coefficient Hom on an unbounded integer complex

The source has Z in every integer degree and only one nonzero differential,
from degree zero to minus one, given by multiplication by two. Its rational
coefficient is injective by divisibility. The fixed Hom differential is positive
precomposition, simultaneous multiplication by minus two and three gives minus six,
and the degree-one cohomology section has an actual nonzero unit coordinate.
The coefficient-three comparison is also evaluated on the genuine right UCT endpoint.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open HomologicalComplex ChainComplex Opposite

namespace MathlibExtTest.HomFixedCoefficientRational

private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev M : C := ModuleCat.of ℤ ℚ
private abbrev twice : V ⟶ V :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
private abbrev unitMap : V ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ))

private def P : ChainComplex C ℤ where
  X _ := V
  d i j := if i = 0 ∧ j = -1 then twice else 0
  shape i j hij := by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      exact (hij (by decide)).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = -1
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h]

private instance : Injective M :=
  (AddCommGrpCat.injective_as_module_iff ℚ).mpr inferInstance

private lemma termsProjective (p : ℤ) : Projective (P.X p) :=
  ModuleCat.projective_of_free (Basis.singleton (Fin 1) ℤ)

private lemma imagesProjective (p q : ℤ) : Projective (Abelian.image (P.d p q)) := by
  let f := P.d p q
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (Basis.singleton (Fin 1) ℤ) f.hom.range
  let e : Abelian.image f ≅ ModuleCat.of ℤ f.hom.range :=
    Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f
  exact Projective.of_iso e.symm (ModuleCat.projective_of_free b)

-- Multiplication by two is seen with the positive precomposition convention.
example : ModuleCat.Hom.hom
    (((homFixedCoefficient P M).d (-1) 0).hom unitMap) (3 : ℤ) = (6 : ℚ) := by
  rw [homFixedCoefficient_d_apply]
  change ((2 : ℤ) * 3) • (1 : ℚ) = (6 : ℚ)
  norm_num

example : ((homFixedCoefficient P M).d 0 1).hom unitMap = 0 := by
  rw [homFixedCoefficient_d_apply]
  change (0 : V ⟶ V) ≫ unitMap = 0
  exact zero_comp _

private abbrev sourceMap : P ⟶ P := (-2 : ℤ) • 𝟙 P
private abbrev coefficientMap : M ⟶ M := (3 : ℤ) • 𝟙 M

example : ModuleCat.Hom.hom
    (((homFixedCoefficientMap sourceMap coefficientMap).f 1).hom unitMap)
      (1 : ℤ) = (-6 : ℚ) := by
  rw [homFixedCoefficientMap_f_apply]
  change (3 : ℤ) • ((-2 : ℤ) • (1 : ℚ)) = (-6 : ℚ)
  norm_num

-- At degree one both adjacent source differentials are zero, so native homology
-- data gives the actual coefficient coordinate; no coordinate isomorphism is assumed.
private abbrev degreeOneData : (P.sc 1).HomologyData :=
  ShortComplex.HomologyData.ofZeros (P.sc 1)
    (by
      change (if (ComplexShape.down ℤ).prev 1 = 0 ∧ (1 : ℤ) = -1 then twice else 0) = 0
      simp)
    (by
      change (if (1 : ℤ) = 0 ∧ (ComplexShape.down ℤ).next 1 = -1 then twice else 0) = 0
      simp)
private abbrev degreeOneIso : P.homology 1 ≅ V := degreeOneData.left.homologyIso
private abbrev homologyUnit : P.homology 1 :=
  ModuleCat.Hom.hom degreeOneIso.inv (1 : ℤ)
private abbrev homologyFunctional : P.homology 1 ⟶ M := degreeOneIso.hom ≫ unitMap

private lemma homologyFunctional_unit :
    ModuleCat.Hom.hom homologyFunctional homologyUnit = (1 : ℚ) := by
  change ModuleCat.Hom.hom (degreeOneIso.inv ≫ degreeOneIso.hom ≫ unitMap)
    (1 : ℤ) = (1 : ℚ)
  rw [Iso.inv_hom_id_assoc]
  change (1 : ℤ) • (1 : ℚ) = (1 : ℚ)
  norm_num

private abbrev cohomologyUnit : (homFixedCoefficient P M).homology 1 :=
  (homFixedCoefficientCohomologyLift P M 1
    (fun p => imagesProjective p ((ComplexShape.down ℤ).next p))).hom homologyFunctional

private lemma restriction_cohomologyUnit :
    (homFixedCoefficientRestriction P M 1).hom cohomologyUnit = homologyFunctional := by
  have h := homFixedCoefficientCohomologyLift_restriction P M 1
    (fun p => imagesProjective p ((ComplexShape.down ℤ).next p))
  exact congrArg (fun f => f.hom homologyFunctional) h

example : ModuleCat.Hom.hom
    ((homFixedCoefficientRestriction P M 1).hom cohomologyUnit) homologyUnit = (1 : ℚ) := by
  rw [restriction_cohomologyUnit]
  exact homologyFunctional_unit

example : cohomologyUnit ≠ 0 := by
  intro h
  have hx := homologyFunctional_unit
  rw [← restriction_cohomologyUnit, h] at hx
  simp at hx

-- Injectivity is earned from the rational divisible group, without source
-- projectivity or support premises in the restriction-isomorphism assertion.
example : IsIso (homFixedCoefficientRestriction P M 1) := by
  infer_instance

private def minusIdentity : P ≅ P where
  hom := -(𝟙 P)
  inv := -(𝟙 P)
  hom_inv_id := by simp
  inv_hom_id := by simp

example : QuasiIso (homFixedCoefficientMap minusIdentity.hom (𝟙 M)) := by
  letI : QuasiIso minusIdentity.hom := inferInstance
  exact homFixedCoefficientMap_quasiIso minusIdentity.hom M

private abbrev UCT := homFixedCoefficientUniversalCoefficientSequence.{0, 0, 0} P M 1
  termsProjective (fun p => imagesProjective p (p - 1))
private abbrev coefficientComparison := homFixedCoefficientUniversalCoefficientSequenceMap.{0, 0, 0}
  (𝟙 P) coefficientMap 1 termsProjective (fun p => imagesProjective p (p - 1))
  termsProjective (fun p => imagesProjective p (p - 1))

example : UCT.ShortExact :=
  homFixedCoefficientUniversalCoefficientSequence_shortExact P M 1
    termsProjective (fun p => imagesProjective p (p - 1))

example : ModuleCat.Hom.hom
    (ULift.down (coefficientComparison.τ₃.hom (ULift.up homologyFunctional)))
      homologyUnit = (3 : ℚ) := by
  rw [homFixedCoefficientUniversalCoefficientSequenceMap_τ₃]
  simp only [homologyMap_id, Functor.map_id, Category.id_comp]
  change (3 : ℤ) • (ModuleCat.Hom.hom homologyFunctional homologyUnit) = (3 : ℚ)
  rw [homologyFunctional_unit]
  norm_num

end MathlibExtTest.HomFixedCoefficientRational
