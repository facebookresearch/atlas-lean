/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import
  MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.CompletelyPositiveHomotopyEquivalence
public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.NClassDirectLimit
public import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.NClassFunctoriality
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Tactic.NormNum

noncomputable section
open scoped CStarAlgebra
open AsymptoticMorphism IteratedAsymptoticAlgebra ContinuousMap.IntervalGluing
attribute [local instance] AsymptoticAlgebra.cStarAlgebra

namespace MathlibExtTest.HomotopyClassAndLimit

private abbrev Paths := C(unitInterval, ℂ)
private abbrev Pair := ℂ × ℂ
private def timeOne : AsymptoticTime := ⟨1, le_rfl⟩
private def coordinate : Paths :=
  ⟨fun s => (s : ℝ) * Complex.I,
    (Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const⟩
private def evalZero : Paths →⋆ₙₐ[ℂ] ℂ := evalAt ℂ 0
private def evalOne : Paths →⋆ₙₐ[ℂ] ℂ := evalAt ℂ 1
private def cpZero : CompletelyPositiveContraction Paths ℂ :=
  CompletelyPositiveContraction.ofHom evalZero
private def cpOne : CompletelyPositiveContraction Paths ℂ :=
  CompletelyPositiveContraction.ofHom evalOne
private def evaluationHomotopy : CompletelyPositiveContraction.Homotopy cpZero cpOne where
  family := CompletelyPositiveContraction.ofHom (NonUnitalStarAlgHom.id ℂ Paths)
  start := fun _ _ => rfl
  finish := fun _ _ => rfl
private def constantAtOne : CompletelyPositiveContraction.Homotopy cpOne cpOne :=
  CompletelyPositiveContraction.Homotopy.refl cpOne

-- The two homomorphisms have different values, but their public homotopy classes agree.
example : cpZero.toAsymptoticMorphism timeOne coordinate = 0 ∧
    cpOne.toAsymptoticMorphism timeOne coordinate = Complex.I ∧
    CompletelyPositiveContraction.mkClass cpZero =
      CompletelyPositiveContraction.mkClass cpOne := by
  refine ⟨?_, ?_, ?_⟩
  · change (0 : ℂ) * Complex.I = 0
    exact zero_mul _
  · change (1 : ℂ) * Complex.I = Complex.I
    exact one_mul _
  · exact (CompletelyPositiveContraction.mkClass_eq_mkClass_iff cpZero cpOne).2
      ⟨evaluationHomotopy⟩

-- Concatenation retains the actual initial and final coefficient values.
example :
    (evaluationHomotopy.trans constantAtOne).family.toAsymptoticMorphism
        timeOne coordinate 0 = 0 ∧
    (evaluationHomotopy.trans constantAtOne).family.toAsymptoticMorphism
        timeOne coordinate 1 = Complex.I := by
  constructor
  · calc
      _ = cpZero.toAsymptoticMorphism timeOne coordinate :=
        (evaluationHomotopy.trans constantAtOne).start timeOne coordinate
      _ = 0 := by change (0 : ℂ) * Complex.I = 0; exact zero_mul _
  · calc
      _ = cpOne.toAsymptoticMorphism timeOne coordinate :=
        (evaluationHomotopy.trans constantAtOne).finish timeOne coordinate
      _ = Complex.I := by change (1 : ℂ) * Complex.I = Complex.I; exact one_mul _

private theorem evaluationsHomotopicN : HomotopicN 0 evalZero evalOne := by
  refine ⟨NonUnitalStarAlgHom.id ℂ Paths, ?_, ?_⟩
  · rw [AsymptoticAlgebra.endpointHom_eq, map_zero_stage]
    rfl
  · rw [AsymptoticAlgebra.endpointHom_eq, map_zero_stage]
    rfl

-- Reversal swaps the genuinely different endpoints of a finite-stage representative.
example : HomotopicN 0 evalOne evalZero ∧
    AsymptoticAlgebra.endpointHom 0 0 ℂ (reverseHom ℂ coordinate) = Complex.I ∧
    AsymptoticAlgebra.endpointHom 0 1 ℂ (reverseHom ℂ coordinate) = 0 := by
  refine ⟨evaluationsHomotopicN.symm, ?_, ?_⟩
  · rw [AsymptoticAlgebra.endpointHom_eq, map_zero_stage]
    change reverseHom ℂ coordinate 0 = Complex.I
    rw [reverseHom_zero]
    change (1 : ℂ) * Complex.I = Complex.I
    exact one_mul _
  · rw [AsymptoticAlgebra.endpointHom_eq, map_zero_stage]
    change reverseHom ℂ coordinate 1 = 0
    rw [reverseHom_one]
    change (0 : ℂ) * Complex.I = 0
    exact zero_mul _

example : classOf 0 evalZero = classOf 0 evalOne :=
  Quotient.sound evaluationsHomotopicN

example : stageTransition 0 Paths ℂ (classOf 0 evalOne) =
    classOf 1 (stageTransitionRepresentative 0 evalOne) :=
  stageTransition_classOf 0 evalOne

-- A nonzero coefficient survives the first asymptotic-algebra inclusion.
example : stageTransitionRepresentative 0 evalOne coordinate = stageHom 0 ℂ Complex.I ∧
    stageHom 0 ℂ Complex.I ≠ 0 := by
  constructor
  · exact congrArg (stageHom 0 ℂ)
      (show evalOne coordinate = Complex.I from one_mul Complex.I)
  · intro h
    have hz : stageHom 0 ℂ Complex.I = stageHom 0 ℂ 0 :=
      h.trans (map_zero (stageHom 0 ℂ)).symm
    exact Complex.I_ne_zero (stageHom_injective 0 ℂ hz)

private def swap : Pair ≃⋆ₐ[ℂ] Pair :=
  { (RingEquiv.prodComm : Pair ≃+* Pair) with
    map_star' := fun _ => rfl
    map_smul' := fun _ _ => rfl }
private def first : Pair →⋆ₙₐ[ℂ] ℂ := NonUnitalStarAlgHom.fst ℂ ℂ ℂ
private def second : Pair →⋆ₙₐ[ℂ] ℂ := NonUnitalStarAlgHom.snd ℂ ℂ ℂ
private def sample : Pair := (Complex.I, 2)

example : IteratedAsymptoticAlgebra 0 Pair = Pair ∧
    map 0 first sample = Complex.I := by
  constructor
  · rfl
  · rw [map_zero_stage]
    rfl

-- The categorical functor acts on a nonidentity projection at a nonzero stage element.
example :
    (NonUnitalCStarAlgCat.iteratedAsymptoticAlgebraFunctor 0).obj
        (NonUnitalCStarAlgCat.of Pair) = NonUnitalCStarAlgCat.of Pair ∧
    (NonUnitalCStarAlgCat.iteratedAsymptoticAlgebraFunctor 1).map first
        (stageHom 0 Pair sample) = stageHom 0 ℂ Complex.I := by
  constructor
  · rfl
  · change IteratedAsymptoticAlgebra.map 1 first (stageHom 0 Pair sample) =
      stageHom 0 ℂ Complex.I
    have hfirst : first sample = (Complex.I : ℂ) := rfl
    have h := DFunLike.congr_fun (stageHom_naturality 0 first) sample
    simp only [NonUnitalStarAlgHom.comp_apply, map_zero_stage] at h
    rw [hfirst] at h
    exact h

private def swappedCocone (n : ℕ) (q : NClasses n Pair ℂ) :
    NClassesDirectLimit Pair ℂ :=
  nClassesDirectLimitOf Pair ℂ n (precompClass n swap.toNonUnitalStarAlgHom q)

private theorem swappedCocone_compatible (i j : ℕ) (h : i ≤ j)
    (q : NClasses i Pair ℂ) :
    swappedCocone i q = swappedCocone j (stageTransitionLE Pair ℂ h q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stageTransitionLE_of_add]
  refine Quotient.inductionOn q ?_
  intro f
  change nClassesDirectLimitOf Pair ℂ i
      (precompClass i swap.toNonUnitalStarAlgHom (classOf i f)) =
    nClassesDirectLimitOf Pair ℂ (i + k)
      (precompClass (i + k) swap.toNonUnitalStarAlgHom
        (stageTransitionFrom i k Pair ℂ (classOf i f)))
  rw [precompClass_classOf, stageTransitionFrom_classOf, precompClass_classOf]
  have hrep :
      precompRepresentative (i + k) swap.toNonUnitalStarAlgHom
          (stageTransitionRepresentativeFrom i k f) =
        stageTransitionRepresentativeFrom i k
          (precompRepresentative i swap.toNonUnitalStarAlgHom f) :=
    NonUnitalStarAlgHom.comp_assoc _ _ _
  rw [hrep]
  have ht := nClassesDirectLimitOf_transition Pair ℂ (Nat.le_add_right i k)
    (classOf i (precompRepresentative i swap.toNonUnitalStarAlgHom f))
  rw [stageTransitionLE_of_add, stageTransitionFrom_classOf] at ht
  exact ht.symm

private def swappedLimit : NClassesDirectLimit Pair ℂ → NClassesDirectLimit Pair ℂ :=
  nClassesDirectLimitLift Pair ℂ swappedCocone swappedCocone_compatible

private theorem swappedLimit_first :
    swappedLimit (nClassesDirectLimitOf Pair ℂ 0 (classOf 0 first)) =
      nClassesDirectLimitOf Pair ℂ 0 (classOf 0 second) := by
  change nClassesDirectLimitLift Pair ℂ swappedCocone swappedCocone_compatible
    (nClassesDirectLimitOf Pair ℂ 0 (classOf 0 first)) = _
  rw [nClassesDirectLimitLift_of]
  rfl

-- The constructed lift changes the projection and agrees on its one-step transition.
example :
    swappedLimit (nClassesDirectLimitOf Pair ℂ 0 (classOf 0 first)) =
        nClassesDirectLimitOf Pair ℂ 0 (classOf 0 second) ∧
    swappedLimit (nClassesDirectLimitOf Pair ℂ 1
        (stageTransition 0 Pair ℂ (classOf 0 first))) =
        nClassesDirectLimitOf Pair ℂ 0 (classOf 0 second) ∧
    precompRepresentative 0 swap.toNonUnitalStarAlgHom first sample = (2 : ℂ) := by
  refine ⟨swappedLimit_first, ?_, ?_⟩
  · have ht := nClassesDirectLimitOf_transition Pair ℂ (Nat.le_add_right 0 1)
      (classOf 0 first)
    rw [stageTransitionLE_of_add, stageTransitionFrom_one] at ht
    rw [ht]
    exact swappedLimit_first
  · rw [precompRepresentative_apply]
    rfl

example {A : Type*} [NonUnitalCStarAlgebra A] (n : ℕ) : stageHom n A 0 = 0 :=
  map_zero _

end MathlibExtTest.HomotopyClassAndLimit
