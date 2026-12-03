/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.AugmentedExactComparison
public import MathlibExt.CategoryTheory.Abelian.RightDerived.CycleClassTransport
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Values of augmented comparisons and lifted cycle classes

The quotient map from the integers to `ℤ/2` is a nonzero map into a
nonprojective exact augmented target. Its actual left-derived comparison
sends the independently projected degree-zero class of `1` to the class
with quotient coordinate `1`; the class of `2` has coordinate zero.

A separate calculation starts with the degree-zero cycle obtained by
injecting `3` into the chosen injective resolution of the integers.
Its independently projected homology class is nonzero. The public
right-derived cycle transport sends the lifted class to the independently
formed lifted target class, detected as `3` in the integers. Negating the
coefficient transformation changes this value to `-3`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace ResolutionComparisonValueTests

private abbrev C := ModuleCat.{0} ℤ

private abbrev integerObject : C := ModuleCat.of ℤ ℤ
private abbrev quotientObject : C := ModuleCat.of ℤ (ZMod 2)

private def quotient : integerObject ⟶ quotientObject :=
  ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2))

private instance : Epi quotient := by
  apply (ModuleCat.epi_iff_surjective quotient).2
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (n := 2) x
  refine ⟨z, ?_⟩
  change (z : ZMod 2) = x
  exact hz

private instance : Projective integerObject :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ ℤ)

private abbrev integerResolution : ProjectiveResolution integerObject :=
  ProjectiveResolution.self integerObject

private abbrev target : ChainComplex C ℕ := (ChainComplex.single₀ C).obj quotientObject

private def chosenComparison : integerResolution.complex ⟶ target :=
  (integerResolution.comparisonToAugmentedExact target (𝟙 target) quotient).val

private theorem chosenComparison_eq :
    chosenComparison = (ChainComplex.single₀ C).map quotient := by
  have h :=
    (integerResolution.comparisonToAugmentedExact target (𝟙 target) quotient).property
  change chosenComparison ≫ 𝟙 target =
    (𝟙 integerResolution.complex) ≫ (ChainComplex.single₀ C).map quotient at h
  have hi : (𝟙 integerResolution.complex) ≫ (ChainComplex.single₀ C).map quotient =
      (ChainComplex.single₀ C).map quotient := by
    exact Category.id_comp ((ChainComplex.single₀ C).map quotient)
  exact h.trans hi

private def integerClass (n : ℤ) : integerResolution.complex.homology 0 :=
  integerResolution.complex.homologyπ 0
    ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.down ℕ) 0 integerObject).inv n)

private theorem integerClass_decode (n : ℤ) :
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 integerObject).hom
      (integerClass n) = n := by
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom
      (ComplexShape.down ℕ) 0 integerObject)
    ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.down ℕ) 0 integerObject).inv n)
  have hc := ConcreteCategory.congr_hom
    (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.down ℕ) 0 integerObject).inv_hom_id
    n
  exact hπ.trans hc

private def derivedInput (n : ℤ) : ((𝟭 C).leftDerived 0).obj integerObject :=
  (integerResolution.isoLeftDerivedObj (𝟭 C) 0).inv (integerClass n)

private def actualComparison :
    ((𝟭 C).leftDerived 0).obj integerObject ⟶ target.homology 0 :=
  (𝟭 C).leftDerivedObjToAugmentedHom target (𝟙 target) quotient 0

private def quotientDecoder : target.homology 0 ⟶ quotientObject :=
  (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 quotientObject).hom

private def augmentedValue (n : ℤ) : ZMod 2 :=
  quotientDecoder (actualComparison (derivedInput n))

private theorem augmentedValue_eq (n : ℤ) : augmentedValue n = (n : ZMod 2) := by
  have ha : (ChainComplex.single₀ C).map quotient ≫ 𝟙 target =
      integerResolution.π ≫ (ChainComplex.single₀ C).map quotient := by
    change (ChainComplex.single₀ C).map quotient ≫ 𝟙 target =
      (𝟙 integerResolution.complex) ≫ (ChainComplex.single₀ C).map quotient
    exact (Category.comp_id ((ChainComplex.single₀ C).map quotient)).trans
      (Category.id_comp ((ChainComplex.single₀ C).map quotient)).symm
  have h := Functor.leftDerivedObjToAugmentedHom_eq (𝟭 C) integerResolution target
    (𝟙 target) quotient ((ChainComplex.single₀ C).map quotient) ha 0
  dsimp only [augmentedValue, actualComparison, derivedInput]
  rw [h]
  change quotientDecoder
      (HomologicalComplex.homologyMap ((ChainComplex.single₀ C).map quotient) 0
        ((integerResolution.isoLeftDerivedObj (𝟭 C) 0).hom
          ((integerResolution.isoLeftDerivedObj (𝟭 C) 0).inv (integerClass n)))) = _
  have hi : (integerResolution.isoLeftDerivedObj (𝟭 C) 0).hom
      ((integerResolution.isoLeftDerivedObj (𝟭 C) 0).inv (integerClass n)) =
        integerClass n := by
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
      ConcreteCategory.congr_hom
        (integerResolution.isoLeftDerivedObj (𝟭 C) 0).inv_hom_id (integerClass n)
  refine (congrArg (fun x => quotientDecoder
    (HomologicalComplex.homologyMap ((ChainComplex.single₀ C).map quotient) 0 x)) hi).trans ?_
  · have hn := ConcreteCategory.congr_hom
      (HomologicalComplex.singleObjHomologySelfIso_hom_naturality
        (ComplexShape.down ℕ) 0 quotient) (integerClass n)
    exact hn.trans ((congrArg quotient (integerClass_decode n)).trans (by simp [quotient]))

/-- The chosen augmented target has a genuinely nonprojective degree-zero term. -/
example : ¬ Projective quotientObject := by
  intro h
  let _ : Projective quotientObject := h
  let a := Projective.factorThru (𝟙 quotientObject) quotient
  have ha := ConcreteCategory.congr_hom
    (Projective.factorThru_comp (𝟙 quotientObject) quotient) (1 : ZMod 2)
  change quotient (a (1 : ZMod 2)) = (1 : ZMod 2) at ha
  have htwo : (2 : ℤ) * a (1 : ZMod 2) = 0 := by
    have hm := a.hom.map_smul (2 : ℤ) (1 : ZMod 2)
    have hz : (2 : ℤ) • (1 : ZMod 2) = 0 := by
      rw [zsmul_eq_mul]
      rw [Int.cast_two, show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_mul]
    rw [hz, map_zero] at hm
    simpa only [smul_eq_mul] using hm.symm
  have hz : a (1 : ZMod 2) = 0 := by
    have htwoInt : (2 : ℤ) * (a.hom (1 : ZMod 2) : ℤ) = 0 := htwo
    exact (mul_eq_zero.mp htwoInt).resolve_left (by norm_num : (2 : ℤ) ≠ 0)
  have hbad : (1 : ZMod 2) = 0 := by
    exact ha.symm.trans ((congrArg quotient hz).trans quotient.hom.map_zero)
  exact one_ne_zero hbad

/-- The actual chosen comparison of complexes evaluates the quotient map at `1`. -/
example : (chosenComparison.f 0) (1 : ℤ) = (1 : ZMod 2) := by
  have hc : chosenComparison.f 0 = quotient :=
    (congrArg (fun f : integerResolution.complex ⟶ target => f.f 0)
      chosenComparison_eq).trans (ChainComplex.single₀_map_f_zero quotient)
  have hq : quotient (1 : ℤ) = (1 : ZMod 2) := by
    change (1 : ZMod 2) = 1
    rfl
  exact (ConcreteCategory.congr_hom hc (1 : ℤ)).trans hq

/-- The canonical derived comparison has the independently computed quotient coordinate `1`. -/
example : augmentedValue 1 = 1 := by
  simpa using augmentedValue_eq 1

/-- Its actual image class is nonzero in the homology of the nonprojective target. -/
example : actualComparison (derivedInput 1) ≠ 0 := by
  intro h
  have hbad : (1 : ZMod 2) = 0 := by
    calc
      1 = quotientDecoder (actualComparison (derivedInput 1)) :=
        (augmentedValue_eq 1).symm
      _ = quotientDecoder 0 := congrArg quotientDecoder h
      _ = 0 := quotientDecoder.hom.map_zero
  exact one_ne_zero hbad

/-- The independently formed class of `2` gives a genuine quotient-zero control. -/
example : augmentedValue 2 = 0 := by
  exact (augmentedValue_eq 2).trans (show (2 : ZMod 2) = 0 from ZMod.natCast_self 2)

private abbrev F : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat.{0}
private abbrev U : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{1} :=
  AddCommGrpCat.uliftFunctor.{1, 0}
private abbrev P : C ⥤ AddCommGrpCat.{1} := F ⋙ U

private instance : F.Additive := by dsimp [F]; infer_instance
private instance : U.Additive := by dsimp [U]; infer_instance
private instance : U.PreservesHomology := by
  have : PreservesFiniteLimits U := inferInstance
  have : PreservesFiniteColimits U := inferInstance
  infer_instance
private instance : P.Additive := by dsimp [P]; infer_instance
private instance : PreservesFiniteLimits F := by dsimp [F]; infer_instance
private instance : PreservesFiniteColimits F := by dsimp [F]; infer_instance
private instance : F.PreservesHomology := by infer_instance

private abbrev R : InjectiveResolution integerObject := injectiveResolution integerObject
private abbrev K : CochainComplex AddCommGrpCat.{0} ℕ :=
  (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
private abbrev T : CochainComplex AddCommGrpCat.{1} ℕ :=
  (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
private abbrev initialComplex : CochainComplex AddCommGrpCat.{0} ℕ :=
  (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
    ((CochainComplex.single₀ C).obj integerObject)
private abbrev mappedInjection : initialComplex ⟶ K :=
  (F.mapHomologicalComplex (ComplexShape.up ℕ)).map R.ι

private abbrev shortInjection : initialComplex.sc 0 ⟶ K.sc 0 :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{0} (ComplexShape.up ℕ) 0).map
    mappedInjection

-- Exactness of the native forgetful functor preserves the actual resolution quasi-isomorphism.
private instance : QuasiIso mappedInjection := by
  dsimp [mappedInjection]
  infer_instance

private abbrev initialData : (initialComplex.sc 0).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofZeros _
    (by
      change F.map (((CochainComplex.single₀ C).obj integerObject).d
        ((ComplexShape.up ℕ).prev 0) 0) = 0
      rw [HomologicalComplex.single_obj_d, F.map_zero])
    (by
      change F.map (((CochainComplex.single₀ C).obj integerObject).d
        0 ((ComplexShape.up ℕ).next 0)) = 0
      rw [HomologicalComplex.single_obj_d, F.map_zero])

private def initialCycle (n : ℤ) : (initialComplex.sc 0).g.hom.ker :=
  ⟨n, by
    have hg := ConcreteCategory.congr_hom initialData.wi n
    change (initialComplex.sc 0).g.hom n = 0
    have hi : initialData.i = 𝟙 _ := rfl
    rw [hi, Category.id_comp] at hg
    have hz : (0 : (initialComplex.sc 0).X₂ ⟶ (initialComplex.sc 0).X₃) n = 0 := by
      change (0 : (initialComplex.sc 0).X₂ →+ (initialComplex.sc 0).X₃) n = 0
      exact AddMonoidHom.zero_apply n
    exact hg.trans hz⟩

private def initialClass (n : ℤ) : initialComplex.homology 0 :=
  (initialComplex.sc 0).homologyπ ((initialComplex.sc 0).abCyclesIso.inv (initialCycle n))

private theorem initialClass_decode (n : ℤ) :
    initialData.homologyIso.hom (initialClass n) = n := by
  let c := (initialComplex.sc 0).abCyclesIso.inv (initialCycle n)
  have hi := ConcreteCategory.congr_hom initialData.cyclesIso_hom_comp_i c
  have hval : initialData.cyclesIso.hom c = n := by
    have hv := (initialComplex.sc 0).abCyclesIso_inv_apply_iCycles (initialCycle n)
    exact (hi.trans hv).trans (show (initialCycle n).val = n from rfl)
  have hπ := ConcreteCategory.congr_hom initialData.homologyπ_comp_homologyIso_hom c
  exact hπ.trans ((congrArg initialData.π hval).trans (by rfl))

private def rawCycle (n : ℤ) : (K.sc 0).g.hom.ker :=
  ⟨shortInjection.τ₂ n, by
    have h := ConcreteCategory.congr_hom shortInjection.comm₂₃ n
    exact h.trans ((congrArg shortInjection.τ₃ (initialCycle n).property).trans
      shortInjection.τ₃.hom.map_zero)⟩

private def rawClass (n : ℤ) : K.homology 0 :=
  (K.sc 0).homologyπ ((K.sc 0).abCyclesIso.inv (rawCycle n))

private theorem homology_image_initialClass (n : ℤ) :
    HomologicalComplex.homologyMap mappedInjection 0 (initialClass n) = rawClass n := by
  let φ : initialComplex.sc 0 ⟶ K.sc 0 :=
    shortInjection
  let c := (initialComplex.sc 0).abCyclesIso.inv (initialCycle n)
  have hc : ShortComplex.cyclesMap φ c = (K.sc 0).abCyclesIso.inv (rawCycle n) := by
    apply (AddCommGrpCat.mono_iff_injective (K.sc 0).iCycles).mp inferInstance
    calc
      (K.sc 0).iCycles (ShortComplex.cyclesMap φ c) =
          φ.τ₂ ((initialComplex.sc 0).iCycles c) :=
        ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c
      _ = φ.τ₂ n := congrArg φ.τ₂
        ((initialComplex.sc 0).abCyclesIso_inv_apply_iCycles (initialCycle n))
      _ = (rawCycle n).val := rfl
      _ = (K.sc 0).iCycles ((K.sc 0).abCyclesIso.inv (rawCycle n)) :=
        ((K.sc 0).abCyclesIso_inv_apply_iCycles (rawCycle n)).symm
  change ShortComplex.homologyMap φ ((initialComplex.sc 0).homologyπ c) = _
  exact (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) c).trans
    (congrArg (K.sc 0).homologyπ hc)

private def scalarDecoder (x : K.homology 0) : ℤ :=
  initialData.homologyIso.hom
    ((asIso (HomologicalComplex.homologyMap mappedInjection 0)).inv x)

private theorem scalarDecoder_rawClass (n : ℤ) : scalarDecoder (rawClass n) = n := by
  dsimp only [scalarDecoder]
  rw [← homology_image_initialClass]
  have h := ConcreteCategory.congr_hom
    (asIso (HomologicalComplex.homologyMap mappedInjection 0)).hom_inv_id (initialClass n)
  exact (congrArg initialData.homologyIso.hom h).trans (initialClass_decode n)

private def liftedCycle (n : ℤ) : (T.sc 0).g.hom.ker :=
  ⟨ULift.up (rawCycle n).val, by
    change (U.map (K.sc 0).g) (ULift.up (rawCycle n).val) = 0
    exact congrArg ULift.up (rawCycle n).property⟩

private abbrev hP : (T.sc 0).LeftHomologyData := (T.sc 0).leftHomologyData

private def cP (n : ℤ) : hP.K :=
  hP.cyclesIso.hom ((T.sc 0).abCyclesIso.inv (liftedCycle n))

private theorem cP_value (n : ℤ) : hP.i (cP n) = ULift.up (rawCycle n).val :=
  (ConcreteCategory.congr_hom hP.cyclesIso_hom_comp_i
    ((T.sc 0).abCyclesIso.inv (liftedCycle n))).trans
      ((T.sc 0).abCyclesIso_inv_apply_iCycles (liftedCycle n))

private def liftedDerivedInput (n : ℤ) : (P.rightDerived 0).obj integerObject :=
  (R.isoRightDerivedObj P 0).inv ((T.sc 0).homologyπ (hP.cyclesIso.inv (cP n)))

private def actualLiftedValue (n : ℤ) : U.obj ((F.rightDerived 0).obj integerObject) :=
  ((F.rightDerivedCompIsoOfPreservesHomology U 0).app integerObject).inv
    ((NatTrans.rightDerived (𝟙 P) 0).app integerObject (liftedDerivedInput n))

private def expectedLiftedValue (n : ℤ) : U.obj ((F.rightDerived 0).obj integerObject) :=
  U.map (R.isoRightDerivedObj F 0).inv (ULift.up (rawClass n))

private theorem actualLiftedValue_eq (n : ℤ) :
    actualLiftedValue n = expectedLiftedValue n := by
  have hval : (𝟙 P : P ⟶ P).app (R.cocomplex.X 0) (hP.i (cP n)) =
      ULift.up (rawCycle n).val := by
    change hP.i (cP n) = ULift.up (rawCycle n).val
    exact cP_value n
  exact Functor.rightDerivedCompIsoOfPreservesHomology_inv_cycleClass F P (𝟙 P)
    integerObject 0 hP (cP n) (rawCycle n) hval

private def liftedDecoder (x : U.obj ((F.rightDerived 0).obj integerObject)) : ℤ :=
  scalarDecoder ((R.isoRightDerivedObj F 0).hom x.down)

private theorem liftedDecoder_expected (n : ℤ) :
    liftedDecoder (expectedLiftedValue n) = n := by
  change scalarDecoder ((R.isoRightDerivedObj F 0).hom
    ((R.isoRightDerivedObj F 0).inv (rawClass n))) = n
  exact (congrArg scalarDecoder
    (ConcreteCategory.congr_hom (R.isoRightDerivedObj F 0).inv_hom_id (rawClass n))).trans
      (scalarDecoder_rawClass n)

private theorem liftedDecoder_actual (n : ℤ) : liftedDecoder (actualLiftedValue n) = n :=
  (congrArg liftedDecoder (actualLiftedValue_eq n)).trans (liftedDecoder_expected n)

private theorem liftedDecoder_zero : liftedDecoder 0 = 0 := by
  change initialData.homologyIso.hom.hom
    ((asIso (HomologicalComplex.homologyMap mappedInjection 0)).inv.hom
      ((R.isoRightDerivedObj F 0).hom.hom 0)) = 0
  rw [map_zero, map_zero, map_zero]

private def actualNegatedValue : U.obj ((F.rightDerived 0).obj integerObject) :=
  ((F.rightDerivedCompIsoOfPreservesHomology U 0).app integerObject).inv
    ((NatTrans.rightDerived (-𝟙 P) 0).app integerObject (liftedDerivedInput 3))

private theorem actualNegatedValue_eq : actualNegatedValue = expectedLiftedValue (-3) := by
  have hval : (-𝟙 P : P ⟶ P).app (R.cocomplex.X 0) (hP.i (cP 3)) =
      ULift.up (rawCycle (-3)).val := by
    rw [cP_value]
    change -(ULift.up (mappedInjection.f 0 (3 : ℤ))) =
      ULift.up (mappedInjection.f 0 (-3 : ℤ))
    exact (congrArg ULift.up ((mappedInjection.f 0).hom.map_neg (3 : ℤ))).symm
  exact Functor.rightDerivedCompIsoOfPreservesHomology_inv_cycleClass F P (-𝟙 P)
    integerObject 0 hP (cP 3) (rawCycle (-3)) hval

/-- The raw cycle class is independently detected as `3` before any derived transport. -/
example : scalarDecoder (rawClass 3) = 3 := scalarDecoder_rawClass 3

/-- It is a genuinely nonzero homology class of the actual mapped injective resolution. -/
example : rawClass 3 ≠ 0 := by
  intro h
  have hzero : scalarDecoder 0 = 0 := by
    change initialData.homologyIso.hom.hom
      ((asIso (HomologicalComplex.homologyMap mappedInjection 0)).inv.hom 0) = 0
    rw [map_zero, map_zero]
  have hbad : (3 : ℤ) = 0 :=
    (scalarDecoder_rawClass 3).symm.trans ((congrArg scalarDecoder h).trans hzero)
  norm_num at hbad

/-- The public cycle transport has value `3` after a genuine carrier-universe lift. -/
example : liftedDecoder (actualLiftedValue 3) = 3 := liftedDecoder_actual 3

/-- The transported class itself is nonzero, as certified by its independent integer decoder. -/
example : actualLiftedValue 3 ≠ 0 := by
  intro h
  have hbad : (3 : ℤ) = 0 :=
    (liftedDecoder_actual 3).symm.trans ((congrArg liftedDecoder h).trans liftedDecoder_zero)
  norm_num at hbad

/-- Negating the actual coefficient transformation gives the integer value `-3`. -/
example : liftedDecoder actualNegatedValue = -3 :=
  (congrArg liftedDecoder actualNegatedValue_eq).trans (liftedDecoder_expected (-3))

/-- The negated coefficient map is distinguished from the positive map by a nonzero sign. -/
example : liftedDecoder actualNegatedValue ≠ liftedDecoder (actualLiftedValue 3) := by
  rw [actualNegatedValue_eq, liftedDecoder_expected, liftedDecoder_actual]
  norm_num

end ResolutionComparisonValueTests
