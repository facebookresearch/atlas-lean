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
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Basis.Basic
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
  ModuleCat.projective_of_free (Module.Basis.singleton (Fin 1) ℤ)

private lemma imagesProjective (p q : ℤ) : Projective (Abelian.image (P.d p q)) := by
  let f := P.d p q
  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid
    (Module.Basis.singleton (Fin 1) ℤ) f.hom.range
  let e : Abelian.image f ≅ ModuleCat.of ℤ f.hom.range :=
    Abelian.imageIsoImage f ≪≫ ModuleCat.imageIsoRange f
  exact Projective.of_iso e.symm (ModuleCat.projective_of_free b)

-- Multiplication by two is seen with the positive precomposition convention.
example : ModuleCat.Hom.hom
    (((homFixedCoefficient P M).d (-1) 0).hom unitMap) (3 : ℤ) = (6 : ℚ) := by
  have h := congrArg (fun k : P.X 0 ⟶ M => ModuleCat.Hom.hom k (3 : ℤ))
    (homFixedCoefficient_d_apply P M (-1) 0 unitMap)
  have hv : ModuleCat.Hom.hom (P.d 0 (-1) ≫ unitMap) (3 : ℤ) = (6 : ℚ) := by
    change ((2 : ℤ) * 3) • (1 : ℚ) = (6 : ℚ)
    norm_num
  exact h.trans hv

example : ((homFixedCoefficient P M).d 0 1).hom unitMap = 0 := by
  have h := homFixedCoefficient_d_apply P M 0 1 unitMap
  have hz : P.d 1 0 ≫ unitMap = 0 := by
    change (0 : V ⟶ V) ≫ unitMap = 0
    exact zero_comp
  exact h.trans hz

private abbrev sourceMap : P ⟶ P := (-2 : ℤ) • 𝟙 P
private abbrev coefficientMap : M ⟶ M := (3 : ℤ) • 𝟙 M

example : ModuleCat.Hom.hom
    (((homFixedCoefficientMap sourceMap coefficientMap).f 1).hom unitMap)
      (1 : ℤ) = (-6 : ℚ) := by
  have h := congrArg (fun k : P.X 1 ⟶ M => ModuleCat.Hom.hom k (1 : ℤ))
    (homFixedCoefficientMap_f_apply sourceMap coefficientMap 1 unitMap)
  have hv : ModuleCat.Hom.hom (sourceMap.f 1 ≫ unitMap ≫ coefficientMap)
      (1 : ℤ) = (-6 : ℚ) := by
    change (3 : ℤ) • ((-2 : ℤ) • (1 : ℚ)) = (-6 : ℚ)
    norm_num
  exact h.trans hv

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

local instance : HasExt.{1} (ModuleCat.{0} ℤ) := HasExt.standard (ModuleCat.{0} ℤ)

private abbrev UCT : ShortComplex AddCommGrpCat.{1} :=
  homFixedCoefficientUniversalCoefficientSequence.{1, 0, 1} (C := C) P M 1
    termsProjective (fun p => imagesProjective p (p - 1))
private abbrev coefficientComparison : UCT ⟶ UCT :=
  homFixedCoefficientUniversalCoefficientSequenceMap.{1, 0, 1} (C := C)
    (𝟙 P) coefficientMap 1 termsProjective (fun p => imagesProjective p (p - 1))
    termsProjective (fun p => imagesProjective p (p - 1))

example : UCT.ShortExact :=
  homFixedCoefficientUniversalCoefficientSequence_shortExact.{1, 0, 1} (C := C) P M 1
    termsProjective (fun p => imagesProjective p (p - 1))

example : ModuleCat.Hom.hom
    (ULift.down ((coefficientComparison.τ₃).hom (ULift.up homologyFunctional)))
      homologyUnit = (3 : ℚ) := by
  let eval (f : UCT.X₃ ⟶ UCT.X₃) : ℚ :=
    ModuleCat.Hom.hom (ULift.down (f.hom (ULift.up homologyFunctional))) homologyUnit
  let rmap : UCT.X₃ ⟶ UCT.X₃ := AddCommGrpCat.uliftFunctor.{1, 0}.map
    ((preadditiveYoneda.obj M).map (homologyMap (𝟙 P) 1).op ≫
      (preadditiveYoneda.map coefficientMap).app (op (P.homology 1)))
  have h : eval coefficientComparison.τ₃ = eval rmap :=
    congrArg eval (homFixedCoefficientUniversalCoefficientSequenceMap_τ₃
      (𝟙 P) coefficientMap 1 termsProjective (fun p => imagesProjective p (p - 1))
      termsProjective (fun p => imagesProjective p (p - 1)))
  have hv : eval rmap = (3 : ℚ) := by
    dsimp only [eval, rmap]
    simp only [homologyMap_id, Functor.map_id, Category.id_comp]
    change (3 : ℤ) • (ModuleCat.Hom.hom homologyFunctional homologyUnit) = (3 : ℚ)
    rw [homologyFunctional_unit]
    norm_num
  exact h.trans hv

end MathlibExtTest.HomFixedCoefficientRational

namespace MathlibExtTest.HomFixedCoefficientRational

/-! The extra integer disk has identity differential from degree one to zero.
Its contraction makes projection onto the original summand a quasi-isomorphism.
The disk summand is nonzero, so that projection is not a chain isomorphism. -/

private lemma diskShape : (ComplexShape.down ℤ).Rel (1 : ℤ) 0 := by decide

private abbrev disk : ChainComplex C ℤ :=
  HomologicalComplex.double (𝟙 V) diskShape

private abbrev diskOneIso : disk.X 1 ≅ V :=
  HomologicalComplex.doubleXIso₀ (𝟙 V) diskShape

private abbrev diskZeroIso : disk.X 0 ≅ V :=
  HomologicalComplex.doubleXIso₁ (𝟙 V) diskShape (by decide : (1 : ℤ) ≠ 0)

private lemma disk_differential : disk.d 1 0 = diskOneIso.hom ≫ diskZeroIso.inv := by
  simpa using HomologicalComplex.double_d (𝟙 V) diskShape (by decide : (1 : ℤ) ≠ 0)

-- The nonzero differential reads as identity in the native integer endpoint coordinates.
example : ModuleCat.Hom.hom
    (diskOneIso.inv ≫ disk.d 1 0 ≫ diskZeroIso.hom) (1 : ℤ) = (1 : ℤ) := by
  rw [disk_differential]
  simp

private def diskContractingHom (i j : ℤ) : disk.X i ⟶ disk.X j :=
  if h : i = 0 ∧ j = 1 then
    eqToHom (congrArg disk.X h.1) ≫ diskZeroIso.hom ≫ diskOneIso.inv ≫
      eqToHom (congrArg disk.X h.2.symm)
  else 0

private lemma diskContractingHom_zero (i j : ℤ) (h : ¬ (i = 0 ∧ j = 1)) :
    diskContractingHom i j = 0 := by
  simp [diskContractingHom, h]

private def diskContraction : Homotopy (𝟙 disk) 0 where
  hom := diskContractingHom
  zero i j hij := by
    apply diskContractingHom_zero
    rintro ⟨rfl, rfl⟩
    exact hij diskShape
  comm i := by
    by_cases hi₀ : i = 0
    · subst i
      change 𝟙 (disk.X 0) = dNext 0 diskContractingHom + prevD 0 diskContractingHom + 0
      rw [dNext_eq diskContractingHom (by decide : (ComplexShape.down ℤ).Rel 0 (-1)),
        prevD_eq diskContractingHom diskShape]
      simp [diskContractingHom, disk_differential, Category.assoc]
    · by_cases hi₁ : i = 1
      · subst i
        change 𝟙 (disk.X 1) = dNext 1 diskContractingHom + prevD 1 diskContractingHom + 0
        rw [dNext_eq diskContractingHom diskShape,
          prevD_eq diskContractingHom (by decide : (ComplexShape.down ℤ).Rel 2 1)]
        simp [diskContractingHom, disk_differential, Category.assoc]
      · exact (HomologicalComplex.isZero_double_X (𝟙 V) diskShape i hi₁ hi₀).eq_of_src _ _

-- This is an actual contraction in every integer degree, rather than an acyclicity premise.
example : Nonempty (Homotopy (𝟙 disk) 0) := ⟨diskContraction⟩

private lemma integerIdentity_ne_zero : (𝟙 V : V ⟶ V) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => ModuleCat.Hom.hom f (1 : ℤ)) h
  change (1 : ℤ) = 0 at hx
  exact one_ne_zero hx

private lemma diskIdentity_ne_zero : (𝟙 disk : disk ⟶ disk) ≠ 0 := by
  intro h
  have hv := congrArg
    (fun f : disk ⟶ disk => diskOneIso.inv ≫ f.f 1 ≫ diskOneIso.hom) h
  have hV : (𝟙 V : V ⟶ V) = 0 := by simpa using hv
  exact integerIdentity_ne_zero hV

example : (𝟙 disk : disk ⟶ disk) ≠ 0 := diskIdentity_ne_zero

private abbrev enlarged : ChainComplex C ℤ := P ⊞ disk
private abbrev diskProjection : enlarged ⟶ P := biprod.fst
private abbrev retainedSection : P ⟶ enlarged := biprod.inl
private abbrev diskInclusion : disk ⟶ enlarged := biprod.inr

private def diskProjectionHomotopyEquiv : HomotopyEquiv enlarged P where
  hom := diskProjection
  inv := retainedSection
  homotopyHomInvId :=
    let h₁ := (diskContraction.compRight diskInclusion).compLeft
      (biprod.snd : enlarged ⟶ disk)
    let h₂ := (Homotopy.refl (diskProjection ≫ retainedSection)).add h₁
    (Homotopy.ofEq (by simp)).trans
      (h₂.symm.trans
        (Homotopy.ofEq (by simp [diskProjection, retainedSection, diskInclusion])))
  homotopyInvHomId := Homotopy.ofEq (by simp [diskProjection, retainedSection])

private instance diskProjectionQuasiIso : QuasiIso diskProjection :=
  diskProjectionHomotopyEquiv.quasiIso_hom

example : QuasiIso diskProjection := inferInstance

private lemma diskProjection_not_isIso : ¬ IsIso diskProjection := by
  intro h
  let : IsIso diskProjection := h
  have hi : diskInclusion = 0 := by
    apply (cancel_mono diskProjection).1
    simp [diskInclusion, diskProjection]
  have hId : (𝟙 disk : disk ⟶ disk) = 0 := by
    have hcomp : diskInclusion ≫ (biprod.snd : enlarged ⟶ disk) = 𝟙 disk := by
      simp [diskInclusion]
    rw [hi, zero_comp] at hcomp
    exact hcomp.symm
  exact diskIdentity_ne_zero hId

-- The same source map is both a quasi-isomorphism and a nonisomorphism of chain complexes.
example : QuasiIso diskProjection ∧ ¬ IsIso diskProjection :=
  ⟨inferInstance, diskProjection_not_isIso⟩

private abbrev rationalDiskMap :
    homFixedCoefficient P M ⟶ homFixedCoefficient enlarged M :=
  homFixedCoefficientMap diskProjection (𝟙 M)

-- Exercise the public injective-coefficient preservation theorem on the new projection.
example : QuasiIso rationalDiskMap :=
  homFixedCoefficientMap_quasiIso diskProjection M

-- The direction is precomposition from the retained complex to the larger one.
private lemma rationalDiskMap_unit :
    (rationalDiskMap.f 1).hom unitMap = diskProjection.f 1 ≫ unitMap :=
  (homFixedCoefficientMap_f_apply diskProjection (𝟙 M) 1 unitMap).trans
    ((Category.assoc (diskProjection.f 1) unitMap (𝟙 M)).symm.trans
      (Category.comp_id (diskProjection.f 1 ≫ unitMap)))

example : (rationalDiskMap.f 1).hom unitMap = diskProjection.f 1 ≫ unitMap :=
  rationalDiskMap_unit

example : retainedSection.f 1 ≫ (rationalDiskMap.f 1).hom unitMap = unitMap := by
  have h := congrArg (fun k : enlarged.X 1 ⟶ M => retainedSection.f 1 ≫ k)
    rationalDiskMap_unit
  have hret : retainedSection.f 1 ≫ diskProjection.f 1 = 𝟙 (P.X 1) :=
    HomologicalComplex.biprod_inl_fst_f P disk 1
  exact h.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun k : P.X 1 ⟶ P.X 1 => k ≫ unitMap) hret).trans
      (Category.id_comp unitMap)))

example : diskInclusion.f 1 ≫ (rationalDiskMap.f 1).hom unitMap = 0 := by
  have h := congrArg (fun k : enlarged.X 1 ⟶ M => diskInclusion.f 1 ≫ k)
    rationalDiskMap_unit
  have hkill : diskInclusion.f 1 ≫ diskProjection.f 1 = 0 :=
    HomologicalComplex.biprod_inr_fst_f P disk 1
  exact h.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun k : disk.X 1 ⟶ P.X 1 => k ≫ unitMap) hkill).trans zero_comp))

private abbrev projectedCohomologyUnit : (homFixedCoefficient enlarged M).homology 1 :=
  (homologyMap rationalDiskMap 1).hom cohomologyUnit

private abbrev retainedHomologyUnit : enlarged.homology 1 :=
  ModuleCat.Hom.hom (homologyMap retainedSection 1) homologyUnit

private lemma projectedCohomologyUnit_restriction :
    (homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit =
      homologyMap diskProjection 1 ≫ homologyFunctional := by
  have h := congrArg
    (fun f : (homFixedCoefficient P M).homology 1 ⟶
        AddCommGrpCat.of (enlarged.homology 1 ⟶ M) => f.hom cohomologyUnit)
    (homFixedCoefficientRestriction_naturality diskProjection (𝟙 M) 1)
  change (homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit =
    homologyMap diskProjection 1 ≫
      ((homFixedCoefficientRestriction P M 1).hom cohomologyUnit) ≫ 𝟙 M at h
  have hr : (homFixedCoefficientRestriction P M 1).hom cohomologyUnit =
      homologyFunctional := restriction_cohomologyUnit
  have hc := congrArg (fun k : P.homology 1 ⟶ M => homologyMap diskProjection 1 ≫ k) hr
  exact (h.trans
    ((Category.assoc (homologyMap diskProjection 1)
      ((homFixedCoefficientRestriction P M 1).hom cohomologyUnit) (𝟙 M)).symm.trans
        (Category.comp_id (homologyMap diskProjection 1 ≫
          ((homFixedCoefficientRestriction P M 1).hom cohomologyUnit))))).trans hc

private lemma retained_homology_section_projection :
    homologyMap retainedSection 1 ≫ homologyMap diskProjection 1 = 𝟙 (P.homology 1) := by
  rw [← homologyMap_comp]
  simp [retainedSection, diskProjection]

private lemma projectedCohomologyUnit_retained :
    homologyMap retainedSection 1 ≫
      ((homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit) =
        homologyFunctional := by
  rw [projectedCohomologyUnit_restriction, ← Category.assoc,
    retained_homology_section_projection, Category.id_comp]

-- The transported class restricts to the original functional on the P summand.
example : homologyMap retainedSection 1 ≫
    ((homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit) =
      homologyFunctional := projectedCohomologyUnit_retained

private lemma projectedCohomologyUnit_readback : ModuleCat.Hom.hom
    ((homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit)
      retainedHomologyUnit = (1 : ℚ) := by
  change ModuleCat.Hom.hom
    (homologyMap retainedSection 1 ≫
      ((homFixedCoefficientRestriction enlarged M 1).hom projectedCohomologyUnit))
        homologyUnit = (1 : ℚ)
  rw [projectedCohomologyUnit_retained]
  exact homologyFunctional_unit

-- The final value is computed on the actual retained unit after applying the induced map.
example : ModuleCat.Hom.hom
    ((homFixedCoefficientRestriction enlarged M 1).hom
      ((homologyMap (homFixedCoefficientMap diskProjection (𝟙 M)) 1).hom cohomologyUnit))
        retainedHomologyUnit = (1 : ℚ) := projectedCohomologyUnit_readback

example : projectedCohomologyUnit ≠ 0 := by
  intro h
  have hv := projectedCohomologyUnit_readback
  rw [h] at hv
  simp at hv

end MathlibExtTest.HomFixedCoefficientRational
