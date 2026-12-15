/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RepresentedFunctorCohomology
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Data.ZMod.Basic

/-!
# Integer and residue classes in unbounded represented cochains

The integer complex has `ℤ` in every degree and only one nonzero differential,
namely multiplication by six from degree `-1` to degree zero. The residue complex
has `ZMod 6` in every degree and zero differential. Reduction gives an actual
cochain map between them.

The native single-source quotient and the representation from the identity
adjunction detect the nonzero class of one, the boundary class of six, and the
noninvertible multiplication-by-three map on residue classes. The complexes are
unbounded, and the homology comparisons are constructed from the adjunction.
The additive coefficient functor `Hom(ZMod 6, -)` fails to preserve the reduction
epimorphism; its class map still computes a zero image of the nonzero integral class.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCoyoneda
open CochainComplex HomComplex

namespace RepresentedIntegerResidueCochainTests

def integers : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
def residues : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 6)
def generator : AddCommGrpCat.{0} := AddCommGrpCat.of (ULift.{0} ℤ)

def integerStep (n : ℤ) : integers ⟶ integers :=
  if n = -1 then (6 : ℤ) • 𝟙 integers else 0

def integerComplex : CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.of (fun _ => integers) integerStep (by
    intro n
    by_cases hn : n = -1
    · subst n
      simp [integerStep]
    · simp [integerStep, hn])

def residueComplex : CochainComplex AddCommGrpCat ℤ :=
  CochainComplex.of (fun _ => residues) (fun _ => 0) (by simp)

@[simp]
theorem residueComplex_d (i j : ℤ) : residueComplex.d i j = 0 := by
  simp [residueComplex, CochainComplex.of.d]

def reductionHom : integers ⟶ residues :=
  AddCommGrpCat.ofHom (Int.castAddHom (ZMod 6))

theorem six_smul_reductionHom : (6 : ℤ) • reductionHom = 0 := by
  ext a
  change (6 : ℤ) • (a : ZMod 6) = 0
  norm_num [zsmul_eq_mul]

def reduction : integerComplex ⟶ residueComplex where
  f _ := reductionHom
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    simp only [integerComplex, residueComplex, CochainComplex.of_d, comp_zero]
    by_cases hi : i = -1
    · simp [integerStep, hi, Linear.smul_comp, six_smul_reductionHom]
    · simp [integerStep, hi]

def integerHom (a : ℤ) : generator ⟶ integers :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv integers).symm a

def residueHom (a : ZMod 6) : generator ⟶ residues :=
  (AddCommGrpCat.uliftZMultiplesAddEquiv residues).symm a

@[simp]
theorem integerHom_apply (a : ℤ) (k : ULift.{0} ℤ) :
    integerHom a k = k.down • a := rfl

@[simp]
theorem residueHom_apply (a : ZMod 6) (k : ULift.{0} ℤ) :
    residueHom a k = k.down • a := rfl

def integerCocycle (a : ℤ) :
    Cocycle ((singleFunctor AddCommGrpCat 0).obj generator) integerComplex 0 :=
  Cocycle.fromSingleMk (integerHom a) (zero_add 0) 1 rfl (by
    change integerHom a ≫ integerStep 0 = 0
    simp [integerStep])

def residueCocycle (a : ZMod 6) :
    Cocycle ((singleFunctor AddCommGrpCat 0).obj generator) residueComplex 0 :=
  Cocycle.fromSingleMk (residueHom a) (zero_add 0) 1 rfl (by
    change residueHom a ≫ 0 = 0
    simp)

def integerClass (a : ℤ) := CohomologyClass.mk (integerCocycle a)
def residueClass (a : ZMod 6) := CohomologyClass.mk (residueCocycle a)

theorem integerHom_reduction (a : ℤ) :
    integerHom a ≫ reductionHom = residueHom (a : ZMod 6) := by
  ext k
  change ((k.down • a : ℤ) : ZMod 6) = k.down • (a : ZMod 6)
  simp [zsmul_eq_mul]

/-- The actual reduction chain map reduces the original cocycle value. -/
theorem integerClass_reduction (a : ℤ) :
    CohomologyClass.postcomp reduction (integerClass a) = residueClass (a : ZMod 6) := by
  rw [integerClass, CohomologyClass.postcomp_mk]
  change CohomologyClass.mk ((Cocycle.fromSingleMk (integerHom a)
    (zero_add 0) 1 rfl _).postcomp reduction) = _
  rw [← Cocycle.fromSingleMk_postcomp]
  change CohomologyClass.mk (Cocycle.fromSingleMk
    (integerHom a ≫ reductionHom) (zero_add 0) 1 rfl _) = _
  rw [integerHom_reduction]
  rfl

/-- A residue class is zero precisely when its represented morphism is zero. -/
theorem residueClass_eq_zero_iff (a : ZMod 6) : residueClass a = 0 ↔ a = 0 := by
  change CohomologyClass.mk (Cocycle.fromSingleMk (residueHom a)
    (zero_add 0) 1 rfl _) = 0 ↔ a = 0
  rw [CohomologyClass.mk_eq_zero_iff,
    Cocycle.fromSingleMk_mem_coboundaries_iff (residueHom a) (zero_add 0) 1 rfl _ (-1) rfl]
  constructor
  · rintro ⟨b, hb⟩
    change b ≫ 0 = residueHom a at hb
    have h := ConcreteCategory.congr_hom hb (ULift.up 1)
    simpa only [AddCommGrpCat.comp_apply, AddCommGrpCat.zero_apply,
      residueHom_apply, one_zsmul] using h.symm
  · rintro rfl
    refine ⟨0, ?_⟩
    ext k
    simp

/-- Six is a genuine boundary, with primitive one in the original degree `-1`. -/
theorem integerClass_six : integerClass 6 = 0 := by
  change CohomologyClass.mk (Cocycle.fromSingleMk (integerHom 6)
    (zero_add 0) 1 rfl _) = 0
  rw [CohomologyClass.mk_eq_zero_iff]
  apply (Cocycle.fromSingleMk_mem_coboundaries_iff (integerHom 6)
    (zero_add 0) 1 rfl _ (-1) rfl).2
  refine ⟨integerHom 1, ?_⟩
  change integerHom 1 ≫ (6 : ℤ) • 𝟙 integers = integerHom 6
  rw [Linear.comp_smul, Category.comp_id]
  ext k
  change (6 : ℤ) • (k.down • (1 : ℤ)) = k.down • (6 : ℤ)
  simp [zsmul_eq_mul, mul_comm]

theorem residueClass_one_nonzero : residueClass 1 ≠ 0 := by
  rw [residueClass_eq_zero_iff]
  norm_num

/-- The class of one in the integer complex survives, detected by reduction. -/
theorem integerClass_one_nonzero : integerClass 1 ≠ 0 := by
  intro h
  have h' := congrArg (CohomologyClass.postcomp reduction) h
  rw [integerClass_reduction, map_zero] at h'
  exact residueClass_one_nonzero h'

def residueScaleThree : residueComplex ⟶ residueComplex where
  f _ := (3 : ℤ) • 𝟙 residues
  comm' i j hij := by
    simp only [residueComplex_d, comp_zero, zero_comp]

/-- The noninvertible residue chain map acts on the original class value. -/
theorem residueClass_scaleThree (a : ZMod 6) :
    CohomologyClass.postcomp residueScaleThree (residueClass a) =
      residueClass ((3 : ℤ) • a) := by
  rw [residueClass, CohomologyClass.postcomp_mk]
  change CohomologyClass.mk ((Cocycle.fromSingleMk (residueHom a)
    (zero_add 0) 1 rfl _).postcomp residueScaleThree) = _
  rw [← Cocycle.fromSingleMk_postcomp]
  have h : residueHom a ≫ (3 : ℤ) • 𝟙 residues = residueHom ((3 : ℤ) • a) := by
    rw [Linear.comp_smul, Category.comp_id]
    ext k
    change (3 : ℤ) • (k.down • a) = k.down • ((3 : ℤ) • a)
    simp [zsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  rw [h]
  rfl

theorem residueClass_two_nonzero : residueClass 2 ≠ 0 := by
  rw [residueClass_eq_zero_iff]
  norm_num

theorem scaleThree_kills_nonzero_two :
    CohomologyClass.postcomp residueScaleThree (residueClass 2) = 0 := by
  rw [residueClass_scaleThree, residueClass_eq_zero_iff]
  norm_num [zsmul_eq_mul]

theorem scaleThree_one_nonzero :
    CohomologyClass.postcomp residueScaleThree (residueClass 1) ≠ 0 := by
  rw [residueClass_scaleThree, residueClass_eq_zero_iff]
  norm_num [zsmul_eq_mul]

/-- The composed chain map is read in the original covariant order. -/
theorem reduction_scaleThree_one :
    CohomologyClass.postcomp (reduction ≫ residueScaleThree) (integerClass 1) =
      residueClass 3 := by
  rw [← CohomologyClass.postcomp_comp, integerClass_reduction, residueClass_scaleThree]
  congr 1
  norm_num [zsmul_eq_mul]

def identityRepresentation :
    preadditiveCoyoneda.obj (op generator) ≅ 𝟭 AddCommGrpCat.{0} :=
  adjunctionRepresentedIso (𝟭 AddCommGrpCat) (𝟭 AddCommGrpCat) Adjunction.id

def integerHomologyClass (a : ℤ) : integerComplex.homology 0 :=
  representedFunctorCycleClass generator (𝟭 AddCommGrpCat) identityRepresentation
    integerComplex 0 (integerHom a) (by
      change integerHom a ≫ integerStep 0 = 0
      simp [integerStep])

def residueHomologyClass (a : ZMod 6) : residueComplex.homology 0 :=
  representedFunctorCycleClass generator (𝟭 AddCommGrpCat) identityRepresentation
    residueComplex 0 (residueHom a) (by change residueHom a ≫ 0 = 0; simp)

theorem integerHomologyClass_read (a : ℤ) :
    (representedCohomologyNatIso generator (𝟭 AddCommGrpCat) identityRepresentation 0).hom.app
        integerComplex (integerHomologyClass a) = integerClass a :=
  representedFunctorCycleClass_read generator _ identityRepresentation integerComplex 0 _ _

theorem residueHomologyClass_read (a : ZMod 6) :
    (representedCohomologyNatIso generator (𝟭 AddCommGrpCat) identityRepresentation 0).hom.app
        residueComplex (residueHomologyClass a) = residueClass a :=
  representedFunctorCycleClass_read generator _ identityRepresentation residueComplex 0 _ _

/-- The nonzero integral class is also nonzero in the actual native homology object. -/
theorem integerHomologyClass_one_nonzero : integerHomologyClass 1 ≠ 0 := by
  intro h
  have h' := congrArg
    ((representedCohomologyNatIso generator (𝟭 AddCommGrpCat) identityRepresentation 0).hom.app
      integerComplex) h
  rw [integerHomologyClass_read, map_zero] at h'
  exact integerClass_one_nonzero h'

/-- Native homology of the actual reduction map respects the constructed classes. -/
theorem integerHomologyClass_reduction (a : ℤ) :
    HomologicalComplex.homologyMap reduction 0 (integerHomologyClass a) =
      residueHomologyClass (a : ZMod 6) := by
  let e := (representedCohomologyNatIso generator (𝟭 AddCommGrpCat) identityRepresentation 0).app
    residueComplex
  apply e.addCommGroupIsoToAddEquiv.injective
  have h := ConcreteCategory.congr_hom
    ((representedCohomologyNatIso generator (𝟭 AddCommGrpCat)
      identityRepresentation 0).hom.naturality reduction) (integerHomologyClass a)
  change e.hom (HomologicalComplex.homologyMap reduction 0 (integerHomologyClass a)) = _
  simpa only [AddCommGrpCat.comp_apply, singleCohomologyClassFunctor,
    integerHomologyClass_read, residueHomologyClass_read, integerClass_reduction] using h

/-- The actual reduction of groups is epimorphic. -/
theorem reductionHom_epi : Epi reductionHom :=
  (AddCommGrpCat.epi_iff_surjective reductionHom).2 ZMod.intCast_surjective

def torsionCoefficient : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (op residues)

/-- A morphism from six-torsion to the integers is zero. -/
theorem torsionIntegerHom_eq_zero (f : residues ⟶ integers) : f = 0 := by
  ext a
  have ha : (6 : ℤ) • a = 0 := by norm_num [zsmul_eq_mul]
  have h := congrArg f.hom ha
  have h' : (6 : ℤ) • f.hom a = 0 := by simpa only [map_zsmul, map_zero] using h
  have h'' : 6 * f.hom a = 0 := by simpa only [zsmul_eq_mul] using h'
  change f.hom a = 0
  omega

/-- Applying `Hom(ZMod 6, -)` to the actual epimorphism fails to be epimorphic. -/
theorem torsionCoefficient_reduction_not_epi :
    ¬ Epi (torsionCoefficient.map reductionHom) := by
  intro h
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective _).1 h (𝟙 residues)
  have h0 : (torsionCoefficient.map reductionHom) f = 0 := by
    change f ≫ reductionHom = 0
    rw [torsionIntegerHom_eq_zero f, zero_comp]
  have hid : (𝟙 residues : residues ⟶ residues) ≠ 0 := by
    intro h'
    have h'' := ConcreteCategory.congr_hom h' (1 : ZMod 6)
    change (1 : ZMod 6) = 0 at h''
    norm_num at h''
  exact hid (hf.symm.trans h0)

theorem torsionCoefficient_map_integerHom (a : ℤ) :
    torsionCoefficient.map (integerHom a) = 0 := by
  ext f
  change f ≫ integerHom a = 0
  exact torsionIntegerHom_eq_zero _

/-- The additive coefficient class map remains available and computes a zero
image of a nonzero class, although this functor fails to preserve the epi above. -/
theorem torsionCoefficient_kills_integer_one :
    singleCohomologyClassCoefficient torsionCoefficient generator integerComplex 0
      (integerClass 1) = 0 := by
  change singleCohomologyClassCoefficient torsionCoefficient generator integerComplex 0
      (CohomologyClass.mk (Cocycle.fromSingleMk (integerHom 1) (zero_add 0) 1 rfl _)) = 0
  simp only [singleCohomologyClassCoefficient_mk, torsionCoefficient_map_integerHom,
    Cocycle.fromSingleMk_zero, CohomologyClass.mk_zero]

end RepresentedIntegerResidueCochainTests
