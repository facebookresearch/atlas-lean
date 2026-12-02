/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic
import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteCycleClass
import MathlibExt.Algebra.Homology.HomologicalComplex.ConcreteHomotopyClass
import MathlibExt.Algebra.Homology.HomologicalComplex.HomotopySplitting
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitDegreeImages
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExactFunctor
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Abel
meta import Mathlib.Tactic.NormNum

/-!
# Split exactness, decomposition and concrete homotopy coordinates

A rational identity complex is split exact through an independently constructed contraction.
An acyclic integer complex has a nonzero incoming boundary but no generalized-inverse
splitting. A rational three-coordinate complex gives nonzero boundary, homology and outgoing
summands, and its actual shear homotopy tests the transfer correction sign. Additive images
of contractions and a nonzero homotopy-degree map retain the native cycle and class data.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace SplitComplexReviewClients.ContractibleRational

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
local instance : Linear ℤ C := CategoryTheory.Linear.preadditiveIntLinear (C := C)

private abbrev objects : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def differential : ∀ n : ℕ, objects (n + 1) ⟶ objects n
  | 0 => 𝟙 Q
  | _ + 1 => 0

private abbrev K : ChainComplex C ℕ :=
  ChainComplex.of objects differential (by intro n; cases n <;> simp [differential])

private lemma d10 : K.d 1 0 = 𝟙 Q := by
  exact ChainComplex.of_d objects differential (0 : ℕ)

private lemma d21 : K.d 2 1 = 0 := by
  exact ChainComplex.of_d objects differential (1 : ℕ)

private def contractingData (i j : ℕ) : K.X i ⟶ K.X j :=
  if h : i = 0 ∧ j = 1 then by
    rcases h with ⟨rfl, rfl⟩
    exact 𝟙 Q
  else 0

private def contraction : Homotopy (𝟙 K) 0 where
  hom := contractingData
  zero i j hij := by
    by_cases h : i = 0 ∧ j = 1
    · rcases h with ⟨rfl, rfl⟩
      exact (hij rfl).elim
    · simp only [contractingData, dif_neg h]
  comm i := by
    rcases i with _ | (_ | n)
    · rw [dNext_eq_zero contractingData 0 (by simp [ComplexShape.down_Rel]),
        prevD_eq contractingData (show (ComplexShape.down ℕ).Rel 1 0 from rfl), d10]
      simp [contractingData]
    · rw [dNext_eq contractingData (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        prevD_eq contractingData (show (ComplexShape.down ℕ).Rel 2 1 from rfl), d10, d21]
      simp [contractingData]
    · exact (isZero_zero C).eq_of_src _ _

private lemma contraction_component : contraction.hom 0 1 = 𝟙 Q := rfl

private def sourceSplitting : Splitting K := Splitting.ofHomotopyIdZero contraction

private lemma splitExact : IsSplitExact K :=
  (isSplitExact_iff_id_nullHomotopic K).2 ⟨contraction⟩

private lemma acyclicK : K.Acyclic := splitExact.2

private def scale (n : ℤ) : K ⟶ K := n • 𝟙 K
private abbrev double : K ⟶ K := scale 2

private lemma scale_component (n : ℤ) (i : ℕ) : (scale n).f i = n • 𝟙 (K.X i) := by
  simpa only [scale, HomologicalComplex.id_f] using
    HomologicalComplex.zsmul_f_apply n (𝟙 K : K ⟶ K) i

private lemma double_comp : double ≫ double = scale 4 := by
  have hn : (2 : ℤ) * 2 = 4 := by norm_num
  simpa only [double, scale, Preadditive.zsmul_comp, Category.id_comp, smul_smul] using
    congrArg (fun n : ℤ => n • (𝟙 K : K ⟶ K)) hn

private def betweenScales (a b : ℤ) : Homotopy (scale a) (scale b) := by
  have hstart : scale a = (a - b) • (𝟙 K : K ⟶ K) + scale b := by
    change a • (𝟙 K : K ⟶ K) = (a - b) • 𝟙 K + b • 𝟙 K
    rw [← add_smul, sub_add_cancel]
  let hs := (contraction.smul (R := ℤ) (a - b)).add (Homotopy.refl (scale b))
  exact (Homotopy.ofEq hstart).trans
    (hs.trans (Homotopy.ofEq (by simp only [smul_zero, zero_add])))

private lemma betweenScales_component (a b : ℤ) :
    (betweenScales a b).hom 0 1 = (a - b) • 𝟙 Q := by
  simp only [betweenScales, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Homotopy.add_hom, Homotopy.smul_hom, Homotopy.refl_hom,
    contraction_component, Pi.zero_apply, zero_add, add_zero]

private def retractHomotopy : Homotopy (𝟙 K) (double ≫ double) := by
  have hunit : (𝟙 K : K ⟶ K) = scale 1 := by
    rw [scale, one_smul]
  exact (Homotopy.ofEq hunit).trans
    ((betweenScales 1 4).trans (Homotopy.ofEq double_comp.symm))

private lemma retract_component : retractHomotopy.hom 0 1 = (-3 : ℤ) • 𝟙 Q := by
  have hcoef : (1 : ℤ) - 4 = -3 := by norm_num
  simpa only [retractHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom,
    betweenScales_component, Pi.zero_apply, zero_add, add_zero] using
      congrArg (fun n : ℤ => n • (𝟙 Q : Q ⟶ Q)) hcoef

private def equivalence : HomotopyEquiv K K where
  hom := double
  inv := double
  homotopyHomInvId := retractHomotopy.symm
  homotopyInvHomId := retractHomotopy.symm

private def retractSplitting : Splitting K :=
  sourceSplitting.ofHomotopyRetract double double retractHomotopy

private def equivalenceSplitting : Splitting K := sourceSplitting.ofHomotopyEquiv equivalence

private lemma retract_inverse_component : retractSplitting.hom 0 1 = 𝟙 Q := by
  have h : K.d 1 0 ≫ retractSplitting.hom 0 1 ≫ K.d 1 0 = K.d 1 0 :=
    retractSplitting.d_h_d 1 0
  rw [d10] at h
  simpa only [Category.id_comp, Category.comp_id] using h

private lemma equivalence_inverse_component : equivalenceSplitting.hom 0 1 = 𝟙 Q := by
  have h : K.d 1 0 ≫ equivalenceSplitting.hom 0 1 ≫ K.d 1 0 = K.d 1 0 :=
    equivalenceSplitting.d_h_d 1 0
  rw [d10] at h
  simpa only [Category.id_comp, Category.comp_id] using h

private lemma rawThree_cycle : ((K.sc 0).g).hom (3 : ℚ) = 0 := by
  have hg : (K.sc 0).g = 0 := K.shape 0 _ (by simp [ComplexShape.down_Rel])
  simp only [hg, ModuleCat.hom_zero, LinearMap.zero_apply]

private lemma rawThree_class_zero : K.moduleCatCycleClass 0 (3 : ℚ) rawThree_cycle = 0 := by
  have hH : IsZero (K.homology 0) :=
    ((K.sc 0).exact_iff_isZero_homology).mp (acyclicK 0)
  letI : Subsingleton (K.homology 0) := ModuleCat.subsingleton_of_isZero hH
  exact Subsingleton.elim _ _

-- The split-exactness criterion is applied to an actual identity differential and contraction.
example : IsSplitExact K ∧ (K.d 1 0).hom (3 : ℚ) = 3 ∧
    (contraction.hom 0 1).hom (3 : ℚ) = 3 := by
  refine ⟨splitExact, ?_, ?_⟩
  · exact ConcreteCategory.congr_hom d10 (3 : ℚ)
  · simp only [contraction_component, ModuleCat.hom_id, LinearMap.id_apply]

-- A nonidentity homotopy retract has a nonzero negative correction and a nonzero inverse.
example : (double.f 0).hom (3 : ℚ) = 6 ∧
    (retractHomotopy.hom 0 1).hom (3 : ℚ) = -9 ∧
      (retractSplitting.hom 0 1).hom (3 : ℚ) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [double, scale_component, ModuleCat.hom_zsmul]
  · norm_num [retract_component, ModuleCat.hom_zsmul]
  · simp only [retract_inverse_component, ModuleCat.hom_id, LinearMap.id_apply]

-- The homotopy-equivalence route independently satisfies the same generalized-inverse law.
example : IsSplit K ∧ (equivalenceSplitting.hom 0 1).hom (3 : ℚ) = 3 := by
  refine ⟨(isSplit_iff_of_homotopyEquiv equivalence).mp splitExact.1, ?_⟩
  simp only [equivalence_inverse_component, ModuleCat.hom_id, LinearMap.id_apply]

-- The nonzero raw degree-zero vector is an actual boundary, and its concrete class is zero.
example : (3 : ℚ) ≠ 0 ∧ (K.d 1 0).hom (3 : ℚ) = 3 ∧
    K.moduleCatCycleClass 0 (3 : ℚ) rawThree_cycle = 0 := by
  refine ⟨by norm_num, ?_, rawThree_class_zero⟩
  exact ConcreteCategory.congr_hom d10 (3 : ℚ)

private abbrev forgetQ : C ⥤ AddCommGrpCat := forget₂ C AddCommGrpCat
private abbrev mappedK := (forgetQ.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
private abbrev mappedContraction := contraction.mapIdZero forgetQ
private abbrev mappedNormalizedContraction :=
  sourceSplitting.mappedContractingHomotopy acyclicK forgetQ

private lemma normalized_source_component : sourceSplitting.normalize.hom 0 1 = 𝟙 Q := by
  have hd : K.d 1 0 ≫ sourceSplitting.normalize.hom 0 1 ≫ K.d 1 0 = K.d 1 0 :=
    sourceSplitting.normalize.d_h_d 1 0
  rw [d10] at hd
  simpa only [Category.id_comp, Category.comp_id] using hd

private lemma mapped_normalized_component :
    mappedNormalizedContraction.hom 0 1 = 𝟙 (forgetQ.obj Q) := by
  rw [HomologicalComplex.Splitting.mappedContractingHomotopy_hom,
    normalized_source_component, forgetQ.map_id Q]

/-- An additive coefficient functor maps the actual contraction with a nonzero component. -/
example : (mappedContraction.hom 0 1).hom (3 : ℚ) = (3 : ℚ) ∧
    mappedContraction.hom 0 1 ≠ 0 := by
  have hm : mappedContraction.hom 0 1 = 𝟙 (forgetQ.obj Q) := by
    rw [Homotopy.mapIdZero_hom, contraction_component, forgetQ.map_id Q]
  refine ⟨?_, ?_⟩
  · exact ConcreteCategory.congr_hom hm (3 : ℚ)
  · intro h
    have hv := ConcreteCategory.congr_hom hm (3 : ℚ)
    rw [h] at hv
    change (0 : ℚ) = 3 at hv
    exact (by norm_num : (0 : ℚ) ≠ 3) hv

/-- Mapping split exactness uses only the actual additive functor and the earned contraction. -/
example : HomologicalComplex.IsSplitExact mappedK ∧ mappedK.Acyclic := by
  have hs : HomologicalComplex.IsSplitExact mappedK := splitExact.map_of_additive forgetQ
  exact ⟨hs, hs.2⟩

/-- The mapped normalized splitting contraction retains the independently determined inverse. -/
example : (mappedNormalizedContraction.hom 0 1).hom (3 : ℚ) = (3 : ℚ) ∧
    (mappedK.sc 0).Exact := by
  refine ⟨?_, sourceSplitting.exact_map_at_of_additive acyclicK forgetQ 0⟩
  exact ConcreteCategory.congr_hom mapped_normalized_component (3 : ℚ)

end SplitComplexReviewClients.ContractibleRational

end

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace SplitComplexReviewClients.NonSplitAcyclicInteger

open scoped ZeroObject

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev T := ModuleCat.of ℤ (ZMod 2)

private def twice : Z ⟶ Z :=
  ModuleCat.ofHom (X := Z) (Y := Z) ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private def reduction : Z ⟶ T :=
  ModuleCat.ofHom (X := Z) (Y := T) (LinearMap.toSpanSingleton ℤ (ZMod 2) 1)

private lemma twice_apply (z : ℤ) : twice.hom z = 2 * z := by
  change (2 : ℤ) • z = 2 * z
  exact zsmul_eq_mul _ _

private lemma reduction_apply (z : ℤ) : reduction.hom z = (z : ZMod 2) := by
  change z • (1 : ZMod 2) = (z : ZMod 2)
  simp only [zsmul_eq_mul, mul_one]

private lemma twice_reduction : twice ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change reduction.hom (twice.hom z) = 0
  rw [twice_apply, reduction_apply, Int.cast_mul]
  rw [show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

private abbrev term : ℕ → C
  | 0 => T
  | 1 => Z
  | 2 => Z
  | _ => 0

private def differential : ∀ n : ℕ, term (n + 1) ⟶ term n
  | 0 => reduction
  | 1 => twice
  | _ => 0

private lemma differential_squared (n : ℕ) :
    differential (n + 1) ≫ differential n = 0 := by
  cases n with
  | zero => exact twice_reduction
  | succ n =>
    cases n with
    | zero => simp only [differential, zero_comp]
    | succ n => simp only [differential, zero_comp]

private abbrev K : ChainComplex C ℕ := ChainComplex.of term differential differential_squared

private lemma d_one_zero : K.d 1 0 = reduction :=
  ChainComplex.of_d term differential 0

private lemma d_two_one : K.d 2 1 = twice :=
  ChainComplex.of_d term differential 1

private lemma d_three_two : K.d 3 2 = 0 :=
  ChainComplex.of_d term differential 2

private lemma exact_zero : K.ExactAt 0 := by
  apply (K.exactAt_iff' (i := 1) (j := 0) (k := 0) (by simp) (by simp)).mpr
  apply (K.sc' 1 0 0).moduleCat_exact_iff.mpr
  intro x _
  change ZMod 2 at x
  obtain ⟨z, hz⟩ :=
    (ZMod.intCast_surjective : Function.Surjective (Int.cast : ℤ → ZMod 2)) x
  refine ⟨z, ?_⟩
  have hv : reduction.hom z = x := (reduction_apply z).trans hz
  exact hv

private lemma exact_one : K.ExactAt 1 := by
  apply (K.exactAt_iff' (i := 2) (j := 1) (k := 0) (by simp) (by simp)).mpr
  apply (K.sc' 2 1 0).moduleCat_exact_iff.mpr
  intro z hz
  change ℤ at z
  have hr : reduction.hom z = 0 := by exact hz
  have hcast : (z : ZMod 2) = 0 := (reduction_apply z).symm.trans hr
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mp hcast
  refine ⟨a, ?_⟩
  have hv : twice.hom a = z := (twice_apply a).trans ha.symm
  exact hv

private lemma exact_two : K.ExactAt 2 := by
  apply (K.exactAt_iff' (i := 3) (j := 2) (k := 1) (by simp) (by simp)).mpr
  apply (K.sc' 3 2 1).moduleCat_exact_iff.mpr
  intro z hz
  change ℤ at z
  have ht : twice.hom z = 0 := by exact hz
  have hz' : (2 : ℤ) * z = 0 := (twice_apply z).symm.trans ht
  have hz0 : z = 0 := (mul_eq_zero.mp hz').resolve_left (by decide)
  refine ⟨0, ?_⟩
  have hzero : (K.d 3 2).hom 0 = (0 : ℤ) := (K.d 3 2).hom.map_zero
  exact hzero.trans hz0.symm

private theorem acyclic : K.Acyclic := by
  intro n
  cases n with
  | zero => exact exact_zero
  | succ n =>
    cases n with
    | zero => exact exact_one
    | succ n =>
      cases n with
      | zero => exact exact_two
      | succ n =>
        apply HomologicalComplex.ExactAt.of_isZero
        change IsZero (0 : C)
        exact isZero_zero C

private lemma two_cycle : (K.sc 1).g (2 : ℤ) = 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom (2 : ℤ) = 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0]
  exact (ConcreteCategory.congr_hom d_one_zero (2 : ℤ)).trans
    ((reduction_apply 2).trans (by decide : ((2 : ℤ) : ZMod 2) = 0))

private lemma six_cycle : (K.sc 1).g (6 : ℤ) = 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom (6 : ℤ) = 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0]
  exact (ConcreteCategory.congr_hom d_one_zero (6 : ℤ)).trans
    ((reduction_apply 6).trans (by decide : ((6 : ℤ) : ZMod 2) = 0))

private def cycleTwo : K.cycles 1 := (K.sc 1).cyclesMk (2 : ℤ) two_cycle

private def classTwo : K.homology 1 := K.moduleCatCycleClass 1 (2 : ℤ) two_cycle

private lemma incoming_cycle : (K.toCycles 2 1).hom (1 : ℤ) = cycleTwo := by
  apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have h := ConcreteCategory.congr_hom (K.toCycles_i 2 1) (1 : ℤ)
  have hvalue : (K.iCycles 1).hom ((K.toCycles 2 1).hom (1 : ℤ)) = (2 : ℤ) := by
    change (K.iCycles 1).hom ((K.toCycles 2 1).hom (1 : ℤ)) = twice.hom 1 at h
    exact h.trans ((twice_apply 1).trans (mul_one 2))
  have hcycle : (K.iCycles 1).hom cycleTwo = (2 : ℤ) :=
    K.moduleCat_iCycles_cyclesMk 1 (2 : ℤ) two_cycle
  exact hvalue.trans hcycle.symm

private lemma classTwo_zero : classTwo = 0 := by
  have h := ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 2 1) (1 : ℤ)
  change (K.homologyπ 1).hom ((K.toCycles 2 1).hom (1 : ℤ)) = 0 at h
  exact (congrArg (K.homologyπ 1).hom incoming_cycle).symm.trans h

private def coefficientThree : K ⟶ K := (3 : ℤ) • 𝟙 K

private lemma coefficientThree_two : (coefficientThree.f 1).hom (2 : ℤ) = (6 : ℤ) := by
  change (3 : ℤ) • (2 : ℤ) = 6
  norm_num

private theorem not_split : ¬ IsSplit K := by
  rintro ⟨s⟩
  let t : Z ⟶ Z := s.hom 1 2
  have h : twice ≫ t ≫ twice = twice := by
    have hs : K.d 2 1 ≫ s.hom 1 2 ≫ K.d 2 1 = K.d 2 1 := s.d_h_d 2 1
    rw [d_two_one] at hs
    exact hs
  have hv := ConcreteCategory.congr_hom h (1 : ℤ)
  change twice.hom (t.hom (twice.hom (1 : ℤ))) = twice.hom (1 : ℤ) at hv
  have ht : t.hom (2 : ℤ) = 2 * t.hom (1 : ℤ) := by
    calc
      t.hom (2 : ℤ) = t.hom ((1 : ℤ) + 1) := rfl
      _ = t.hom (1 : ℤ) + t.hom (1 : ℤ) := t.hom.map_add 1 1
      _ = 2 * t.hom (1 : ℤ) := (two_mul _).symm
  have htwo : twice.hom (1 : ℤ) = (2 : ℤ) :=
    (twice_apply 1).trans (mul_one 2)
  have hpoint : twice.hom (t.hom (2 : ℤ)) = (2 : ℤ) :=
    (congrArg (fun z : ℤ => twice.hom (t.hom z)) htwo).symm.trans (hv.trans htwo)
  have hlinear : (4 : ℤ) * t.hom (1 : ℤ) = 2 := by
    calc
      (4 : ℤ) * t.hom (1 : ℤ) = 2 * (2 * t.hom (1 : ℤ)) := by ring
      _ = 2 * t.hom (2 : ℤ) := congrArg (fun z : ℤ => 2 * z) ht.symm
      _ = twice.hom (t.hom (2 : ℤ)) := (twice_apply _).symm
      _ = 2 := hpoint
  omega

example : K.Acyclic := acyclic

example (n : ℕ) : IsZero (K.homology n) := (acyclic n).isZero_homology

example : LinearMap.range (K.sc 1).f.hom = LinearMap.ker (K.sc 1).g.hom :=
  ShortComplex.Exact.moduleCat_range_eq_ker (acyclic 1)

example : (K.iCycles 1).hom cycleTwo = (2 : ℤ) :=
  K.moduleCat_iCycles_cyclesMk 1 (2 : ℤ) two_cycle

example : cycleTwo ≠ 0 := by
  intro h
  have hv := K.moduleCat_iCycles_cyclesMk 1 (2 : ℤ) two_cycle
  change (K.iCycles 1).hom cycleTwo = (2 : ℤ) at hv
  rw [h, map_zero] at hv
  exact (by decide : (0 : ℤ) ≠ 2) hv

example : (K.toCycles 2 1).hom (1 : ℤ) = cycleTwo := incoming_cycle

example : classTwo = 0 := classTwo_zero

example : (K.sc 1).g (1 : ℤ) ≠ 0 := by
  change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom (1 : ℤ) ≠ 0
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0]
  have hvalue : (K.d 1 0).hom (1 : ℤ) = (1 : ZMod 2) :=
    (ConcreteCategory.congr_hom d_one_zero (1 : ℤ)).trans (reduction_apply 1)
  intro hz
  exact (by decide : (1 : ZMod 2) ≠ 0) (hvalue.symm.trans hz)

example : (coefficientThree.f 1).hom (2 : ℤ) = (6 : ℤ) := coefficientThree_two

example : homologyMap coefficientThree 1 classTwo =
    K.moduleCatCycleClass 1 (6 : ℤ) six_cycle := by
  have h := moduleCatCycleClass_naturality coefficientThree 1 (2 : ℤ) two_cycle
  have hvalue : (ConcreteCategory.hom (coefficientThree.f 1)) (2 : ℤ) = (6 : ℤ) := by
    exact coefficientThree_two
  simpa only [classTwo, hvalue] using h

example : ¬ IsSplit K := not_split

example : ¬ IsSplitExact K := fun h => not_split h.1

example : ¬ Nonempty (Homotopy (𝟙 K) 0) := by
  intro h
  exact not_split ((isSplitExact_iff_id_nullHomotopic K).mpr h).1

end SplitComplexReviewClients.NonSplitAcyclicInteger

end

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace SplitComplexReviewClients.NonzeroDegreeDecomposition

open scoped ZeroObject

private abbrev MC := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev V := ModuleCat.of ℚ (ℚ × (ℚ × ℚ))

private def incoming : Q ⟶ V :=
  ModuleCat.ofHom (LinearMap.inl ℚ ℚ (ℚ × ℚ))

private def outgoing : V ⟶ Q := ModuleCat.ofHom
  ((LinearMap.snd ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))

private def incomingInverse : V ⟶ Q :=
  ModuleCat.ofHom (LinearMap.fst ℚ ℚ (ℚ × ℚ))

private def outgoingInverse : Q ⟶ V := ModuleCat.ofHom
  ((LinearMap.inr ℚ ℚ (ℚ × ℚ)).comp (LinearMap.inr ℚ ℚ ℚ))

private def middleProjection : V ⟶ Q := ModuleCat.ofHom
  ((LinearMap.fst ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ (ℚ × ℚ)))

private abbrev X : ℕ → MC
  | 1 => V
  | _ => Q

private def differential : ∀ n, X (n + 1) ⟶ X n
  | 0 => outgoing
  | 1 => incoming
  | _ + 2 => 0

private abbrev K : ChainComplex MC ℕ := ChainComplex.of X differential (by
  intro n
  cases n with
  | zero =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  | succ n => cases n <;> exact CategoryTheory.Limits.zero_comp)

private theorem d10 : K.d 1 0 = outgoing := ChainComplex.of_d X differential 0
private theorem d21 : K.d 2 1 = incoming := ChainComplex.of_d X differential 1

private def inverseFamily : ∀ i j : ℕ, K.X i ⟶ K.X j
  | 0, 1 => outgoingInverse
  | 1, 2 => incomingInverse
  | _, _ => 0

private theorem inverseFamily_zero (i j : ℕ)
    (hij : ¬ (ComplexShape.down ℕ).Rel j i) : inverseFamily i j = 0 := by
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact False.elim (hij (by decide))
      | succ j => rfl
  | succ i =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => exact False.elim (hij (by decide))
          | succ j => rfl
    | succ i => rfl

private def splitting : Splitting K where
  hom := inverseFamily
  zero := inverseFamily_zero
  d_h_d i j := by
    by_cases hij : i = j + 1
    · subst i
      change ChainComplex.of.d X differential (j + 1) j ≫
        inverseFamily j (j + 1) ≫ ChainComplex.of.d X differential (j + 1) j =
          ChainComplex.of.d X differential (j + 1) j
      simp only [ChainComplex.of_d]
      cases j with
      | zero =>
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      | succ j =>
        cases j with
        | zero =>
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl
        | succ j =>
          change (0 : K.X (j + 2 + 1) ⟶ K.X (j + 2)) ≫ _ ≫ 0 = 0
          simp only [zero_comp, comp_zero]
    · change ChainComplex.of.d X differential i j ≫ inverseFamily j i ≫
        ChainComplex.of.d X differential i j = ChainComplex.of.d X differential i j
      have hd' : ChainComplex.of.d X differential i j = 0 :=
        ChainComplex.of_d_ne X differential hij
      simp only [hd', zero_comp, comp_zero]

private theorem normalizedOutgoing : splitting.normalize.hom 0 1 = outgoingInverse := by
  rw [Splitting.normalize_hom, ChainComplex.next_nat_zero]
  have hd : K.d 0 0 = 0 := K.shape 0 0 (by decide)
  rw [hd, zero_comp, sub_zero, Category.id_comp, Splitting.reflexive_hom]
  rw [d10]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private theorem normalizedIncoming : splitting.normalize.hom 1 2 = incomingInverse := by
  rw [Splitting.normalize_hom]
  rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0]
  simp only [Splitting.reflexive_hom]
  have hd₀ : ChainComplex.of.d X differential 1 0 = outgoing := d10
  have hd₁ : ChainComplex.of.d X differential 2 1 = incoming := d21
  rw [hd₀, hd₁]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b, c⟩
  change a - 0 = a
  exact sub_zero a

private theorem cycleRetraction_coordinates (x : K.X 1) :
    (K.iCycles 1).hom ((splitting.cyclesRetraction 1).hom x) =
      (x.1, (x.2.1, 0)) := by
  have h := ConcreteCategory.congr_hom (splitting.cyclesRetraction_iCycles 1) x
  rw [Homotopy.dNext_succ_chainComplex, d10, normalizedOutgoing] at h
  rcases x with ⟨a, b, c⟩
  change (K.iCycles 1).hom ((splitting.cyclesRetraction 1).hom (a, (b, c))) =
    (a, (b, c)) - (0, (0, c)) at h
  have hc : ((a, (b, c)) : ℚ × (ℚ × ℚ)) - (0, (0, c)) = (a, (b, 0)) := by
    ext <;> simp
  exact h.trans hc

private theorem incomingProjection_coordinates (x : K.X 1) :
    (prevD 1 splitting.normalize.hom).hom x = (x.1, (0, 0)) := by
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 := ChainComplex.prev ℕ 1
  change (splitting.normalize.hom 1 ((ComplexShape.down ℕ).prev 1) ≫
    K.d ((ComplexShape.down ℕ).prev 1) 1).hom x = _
  rw [hprev, d21, normalizedIncoming]
  rfl

private def cyclePoint (a b : ℚ) : K.cycles 1 :=
  (K.sc 1).cyclesMk (a, (b, 0)) (by
    change (K.d 1 ((ComplexShape.down ℕ).next 1)).hom (a, (b, 0)) = 0
    rw [show (ComplexShape.down ℕ).next 1 = 0 from ChainComplex.next_nat_succ 0, d10]
    rfl)

private theorem cyclePoint_inclusion (a b : ℚ) :
    (K.iCycles 1).hom (cyclePoint a b) = (a, (b, 0)) :=
  moduleCat_iCycles_cyclesMk K 1 _ _

private def classPoint (b : ℚ) : K.homology 1 :=
  (K.homologyπ 1).hom (cyclePoint 0 b)

private abbrev Boundary : MC := kernel (K.homologyπ 1)
private abbrev Outgoing : MC := cokernel (K.iCycles 1)
private abbrev IncomingImage : MC := Abelian.image (K.d 2 1)
private abbrev CanonicalIncomingImage : MC :=
  Abelian.image (K.d ((ComplexShape.down ℕ).prev 1) 1)
private abbrev OutgoingImage : MC := Abelian.image (K.d 1 0)
private abbrev CanonicalOutgoingImage : MC :=
  Abelian.image (K.d 1 ((ComplexShape.down ℕ).next 1))

private def boundaryLift : Q ⟶ Boundary :=
  kernel.lift (K.homologyπ 1) (K.toCycles 2 1) (K.toCycles_comp_homologyπ 2 1)

private def boundaryPoint (a : ℚ) : Boundary := boundaryLift.hom a

private theorem boundaryPoint_inclusion (a : ℚ) :
    (K.iCycles 1).hom ((kernel.ι (K.homologyπ 1)).hom (boundaryPoint a)) =
      (a, (0, 0)) := by
  have h := ConcreteCategory.congr_hom
    (kernel.lift_ι (K.homologyπ 1) (K.toCycles 2 1)
      (K.toCycles_comp_homologyπ 2 1)) a
  change (kernel.ι (K.homologyπ 1)).hom (boundaryPoint a) = (K.toCycles 2 1).hom a at h
  have hd := ConcreteCategory.congr_hom (K.toCycles_i 2 1) a
  change (K.iCycles 1).hom ((K.toCycles 2 1).hom a) = (K.d 2 1).hom a at hd
  rw [d21] at hd
  exact (congrArg (K.iCycles 1).hom h).trans hd

private theorem classPoint_inclusion (b : ℚ) :
    (splitting.homologyInclusionComponent 1).hom (classPoint b) = (0, (b, 0)) := by
  have h := ConcreteCategory.congr_hom
    (splitting.homologyπ_homologyInclusionComponent 1) (cyclePoint 0 b)
  change (splitting.homologyInclusionComponent 1).hom (classPoint b) =
    (K.iCycles 1).hom (cyclePoint 0 b) -
      (prevD 1 splitting.normalize.hom).hom ((K.iCycles 1).hom (cyclePoint 0 b)) at h
  rw [cyclePoint_inclusion] at h
  have hi := incomingProjection_coordinates ((0, (b, 0)) : K.X 1)
  change (splitting.homologyInclusionComponent 1).hom (classPoint b) =
    (0, (b, 0)) - (prevD 1 splitting.normalize.hom).hom (0, (b, 0)) at h
  rw [hi] at h
  have hc : ((0, (b, 0)) : ℚ × (ℚ × ℚ)) - (0, (0, 0)) = (0, (b, 0)) := by
    ext <;> simp
  exact h.trans hc

private def outgoingPoint (c : ℚ) : Outgoing :=
  (cokernel.π (K.iCycles 1)).hom (0, (0, c))

private theorem outgoingPoint_section (c : ℚ) :
    (splitting.outgoingCokernelSection 1).hom (outgoingPoint c) = (0, (0, c)) := by
  have h := ConcreteCategory.congr_hom
    (splitting.outgoingCokernelProjectionSection 1) ((0, (0, c)) : K.X 1)
  rw [Homotopy.dNext_succ_chainComplex, d10, normalizedOutgoing] at h
  exact h

private def previousDegreeIso : K.X ((ComplexShape.down ℕ).prev 1) ≅ Q :=
  K.XIsoOfEq (ChainComplex.prev ℕ 1)
private def nextDegreeIso : K.X ((ComplexShape.down ℕ).next 1) ≅ Q :=
  K.XIsoOfEq (ChainComplex.next_nat_succ 0)

private def boundaryImagePoint (a : ℚ) : IncomingImage :=
  (Abelian.factorThruImage (K.d 2 1)).hom a
private theorem boundaryImagePoint_inclusion (a : ℚ) :
    (Abelian.image.ι (K.d 2 1)).hom (boundaryImagePoint a) = (a, (0, 0)) := by
  have h := ConcreteCategory.congr_hom (Abelian.image.fac (K.d 2 1)) a
  rw [d21] at h
  exact h

private def outgoingImagePoint (c : ℚ) : OutgoingImage :=
  (Abelian.factorThruImage (K.d 1 0)).hom ((0, (0, c)) : K.X 1)
private theorem outgoingImagePoint_inclusion (c : ℚ) :
    (Abelian.image.ι (K.d 1 0)).hom (outgoingImagePoint c) = c := by
  have h := ConcreteCategory.congr_hom (Abelian.image.fac (K.d 1 0))
    ((0, (0, c)) : K.X 1)
  rw [d10] at h
  exact h

private def incomingCokernelIso : cokernel (K.d 2 1) ≅
    cokernel (K.d ((ComplexShape.down ℕ).prev 1) 1) :=
  cokernel.mapIso (K.d 2 1) (K.d ((ComplexShape.down ℕ).prev 1) 1)
    previousDegreeIso.symm (Iso.refl (K.X 1)) (by
      have hp : (ComplexShape.down ℕ).prev 1 = 2 := ChainComplex.prev ℕ 1
      have h := (K.XIsoOfEq_inv_comp_d hp 1).symm
      change K.d 2 1 = previousDegreeIso.inv ≫ K.d ((ComplexShape.down ℕ).prev 1) 1 at h
      simpa only [Iso.refl_hom, Category.comp_id, Iso.symm_hom] using h)

private def incomingImageIso : IncomingImage ≅ CanonicalIncomingImage :=
  kernel.mapIso (cokernel.π (K.d 2 1))
    (cokernel.π (K.d ((ComplexShape.down ℕ).prev 1) 1))
    (Iso.refl (K.X 1)) incomingCokernelIso (by
      simp only [incomingCokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc,
        Iso.refl_hom, Category.id_comp])

private theorem incomingImageIso_inclusion : incomingImageIso.hom ≫
    Abelian.image.ι (K.d ((ComplexShape.down ℕ).prev 1) 1) = Abelian.image.ι (K.d 2 1) := by
  simp only [incomingImageIso, kernel.mapIso, kernel.map, Abelian.image.ι, kernel.lift_ι,
    Iso.refl_hom, Category.comp_id]

private def outgoingCokernelIso : cokernel (K.d 1 0) ≅
    cokernel (K.d 1 ((ComplexShape.down ℕ).next 1)) :=
  cokernel.mapIso (K.d 1 0) (K.d 1 ((ComplexShape.down ℕ).next 1))
    (Iso.refl (K.X 1)) nextDegreeIso.symm (by
      have hn : (ComplexShape.down ℕ).next 1 = 0 := ChainComplex.next_nat_succ 0
      have h := K.d_comp_XIsoOfEq_inv hn 1
      change K.d 1 0 ≫ nextDegreeIso.inv = K.d 1 ((ComplexShape.down ℕ).next 1) at h
      simpa only [Iso.refl_hom, Category.id_comp, Iso.symm_hom] using h)

private def outgoingImageIso : OutgoingImage ≅ CanonicalOutgoingImage :=
  kernel.mapIso (cokernel.π (K.d 1 0))
    (cokernel.π (K.d 1 ((ComplexShape.down ℕ).next 1)))
    nextDegreeIso.symm outgoingCokernelIso (by
      simp only [outgoingCokernelIso, cokernel.mapIso, cokernel.map, cokernel.π_desc, Iso.symm_hom])

private theorem outgoingImageIso_factor :
    Abelian.factorThruImage (K.d 1 0) ≫ outgoingImageIso.hom =
      Abelian.factorThruImage (K.d 1 ((ComplexShape.down ℕ).next 1)) := by
  have hι : outgoingImageIso.hom ≫
      Abelian.image.ι (K.d 1 ((ComplexShape.down ℕ).next 1)) =
      Abelian.image.ι (K.d 1 0) ≫ nextDegreeIso.inv := by
    simp only [outgoingImageIso, kernel.mapIso, kernel.map, Abelian.image.ι,
      kernel.lift_ι, Iso.symm_hom]
  have hn : (ComplexShape.down ℕ).next 1 = 0 := ChainComplex.next_nat_succ 0
  have hd := K.d_comp_XIsoOfEq_inv hn 1
  change K.d 1 0 ≫ nextDegreeIso.inv = K.d 1 ((ComplexShape.down ℕ).next 1) at hd
  apply (cancel_mono (Abelian.image.ι (K.d 1 ((ComplexShape.down ℕ).next 1)))).mp
  calc
    (Abelian.factorThruImage (K.d 1 0) ≫ outgoingImageIso.hom) ≫
        Abelian.image.ι (K.d 1 ((ComplexShape.down ℕ).next 1)) =
        Abelian.factorThruImage (K.d 1 0) ≫
          (outgoingImageIso.hom ≫
            Abelian.image.ι (K.d 1 ((ComplexShape.down ℕ).next 1))) := Category.assoc _ _ _
    _ = Abelian.factorThruImage (K.d 1 0) ≫
        (Abelian.image.ι (K.d 1 0) ≫ nextDegreeIso.inv) :=
      congrArg (fun f => Abelian.factorThruImage (K.d 1 0) ≫ f) hι
    _ = (Abelian.factorThruImage (K.d 1 0) ≫ Abelian.image.ι (K.d 1 0)) ≫
        nextDegreeIso.inv := (Category.assoc _ _ _).symm
    _ = K.d 1 0 ≫ nextDegreeIso.inv :=
      congrArg (fun f => f ≫ nextDegreeIso.inv) (Abelian.image.fac (K.d 1 0))
    _ = K.d 1 ((ComplexShape.down ℕ).next 1) := hd
    _ = Abelian.factorThruImage (K.d 1 ((ComplexShape.down ℕ).next 1)) ≫
        Abelian.image.ι (K.d 1 ((ComplexShape.down ℕ).next 1)) :=
      (Abelian.image.fac (K.d 1 ((ComplexShape.down ℕ).next 1))).symm

private abbrev outgoingComparison : CanonicalOutgoingImage ⟶ Outgoing :=
  (outgoingImageCokernelIso K 1).hom
private theorem outgoingComparison_projection :
    Abelian.factorThruImage (K.d 1 ((ComplexShape.down ℕ).next 1)) ≫ outgoingComparison =
      cokernel.π (K.iCycles 1) := outgoingImageCokernelIso_π_hom K 1

private theorem outgoingImagePoint_quotient (c : ℚ) :
    outgoingComparison.hom (outgoingImageIso.hom.hom (outgoingImagePoint c)) = outgoingPoint c := by
  have h := ConcreteCategory.congr_hom
    (show Abelian.factorThruImage (K.d 1 0) ≫ outgoingImageIso.hom ≫ outgoingComparison =
      cokernel.π (K.iCycles 1) from by
        rw [← Category.assoc, outgoingImageIso_factor, outgoingComparison_projection])
    ((0, (0, c)) : K.X 1)
  exact h

private theorem boundaryPoint_nonzero : boundaryPoint 1 ≠ 0 := by
  intro h
  have hc := boundaryPoint_inclusion 1
  rw [h, map_zero, map_zero] at hc
  exact (by decide : (0 : ℚ) ≠ 1) (congrArg Prod.fst hc)

private theorem classPoint_nonzero : classPoint 1 ≠ 0 := by
  intro h
  have hc := classPoint_inclusion 1
  rw [h, map_zero] at hc
  exact (by decide : (0 : ℚ) ≠ 1) (congrArg (fun x : ℚ × (ℚ × ℚ) => x.2.1) hc)

private theorem outgoingPoint_nonzero : outgoingPoint 1 ≠ 0 := by
  intro h
  have hc := outgoingPoint_section 1
  rw [h, map_zero] at hc
  exact (by decide : (0 : ℚ) ≠ 1) (congrArg (fun x : ℚ × (ℚ × ℚ) => x.2.2) hc)

private theorem boundaryImagePoint_nonzero : boundaryImagePoint 1 ≠ 0 := by
  intro h
  have hc := boundaryImagePoint_inclusion 1
  rw [h, map_zero] at hc
  exact (by decide : (0 : ℚ) ≠ 1) (congrArg Prod.fst hc)

private theorem outgoingImagePoint_nonzero : outgoingImagePoint 1 ≠ 0 := by
  intro h
  have hc := outgoingImagePoint_inclusion 1
  rw [h, map_zero] at hc
  exact (by decide : (0 : ℚ) ≠ 1) hc

section CanonicalDegree

-- These are the choices used by degreeDecompositionIso itself.
local instance instBoundaryHomologyBiproduct :
    HasBinaryBiproduct Boundary (K.homology 1) :=
  splitting.hasBoundaryHomologyBiproduct 1
private abbrev BoundaryHomology : MC := Boundary ⊞ K.homology 1
local instance instDegreeDecompositionBiproduct :
    HasBinaryBiproduct (BoundaryHomology) Outgoing :=
  splitting.hasDegreeDecompositionBiproduct 1

private abbrev Degree : MC := BoundaryHomology ⊞ Outgoing
private abbrev boundaryInl : Boundary ⟶ BoundaryHomology := biprod.inl
private abbrev homologyInr : K.homology 1 ⟶ BoundaryHomology := biprod.inr
private abbrev degreeInl : BoundaryHomology ⟶ Degree := biprod.inl
private abbrev outgoingInr : Outgoing ⟶ Degree := biprod.inr
private abbrev degreeFst : Degree ⟶ BoundaryHomology := biprod.fst

example :
    (splitting.cyclesBoundaryHomologyIso 1).inv.hom
      (boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7)) =
        cyclePoint 3 7 := by
  apply (ModuleCat.mono_iff_injective (K.iCycles 1)).mp inferInstance
  have hb := ConcreteCategory.congr_hom (splitting.cyclesBoundaryHomologyIso_inl_inv 1)
    (boundaryPoint 3)
  have hh := ConcreteCategory.congr_hom (splitting.cyclesBoundaryHomologyIso_inr_inv 1)
    (classPoint 7)
  have hs := ConcreteCategory.congr_hom (splitting.homologyCycleSection_iCycles 1)
    (classPoint 7)
  change (splitting.cyclesBoundaryHomologyIso 1).inv.hom
    (boundaryInl.hom (boundaryPoint 3)) =
      (kernel.ι (K.homologyπ 1)).hom (boundaryPoint 3) at hb
  change (splitting.cyclesBoundaryHomologyIso 1).inv.hom
    (homologyInr.hom (classPoint 7)) =
      (splitting.homologyCycleSection 1).hom (classPoint 7) at hh
  change (K.iCycles 1).hom ((splitting.homologyCycleSection 1).hom (classPoint 7)) =
    (splitting.homologyInclusionComponent 1).hom (classPoint 7) at hs
  rw [(splitting.cyclesBoundaryHomologyIso 1).inv.hom.map_add, hb, hh]
  rw [(K.iCycles 1).hom.map_add, hs, boundaryPoint_inclusion, classPoint_inclusion,
    cyclePoint_inclusion]
  change ((3, (0, 0)) : ℚ × (ℚ × ℚ)) + (0, (7, 0)) = (3, (7, 0))
  ext <;> simp

private def degreeCoordinates (a b c : ℚ) :
    Degree :=
  degreeInl.hom (boundaryInl.hom (boundaryPoint a) + homologyInr.hom (classPoint b)) +
    outgoingInr.hom (outgoingPoint c)

private theorem degreeCoordinates_inverse (a b c : ℚ) :
    (splitting.degreeDecompositionIso 1).inv.hom (degreeCoordinates a b c) =
      (a, (b, c)) := by
  have hb := ConcreteCategory.congr_hom (splitting.degreeDecompositionIso_boundary_inv 1)
    (boundaryPoint a)
  have hh := ConcreteCategory.congr_hom (splitting.degreeDecompositionIso_homology_inv 1)
    (classPoint b)
  have ho := ConcreteCategory.congr_hom (splitting.degreeDecompositionIso_outgoing_inv 1)
    (outgoingPoint c)
  change (splitting.degreeDecompositionIso 1).inv.hom
    (degreeInl.hom (boundaryInl.hom (boundaryPoint a))) =
      (K.iCycles 1).hom ((kernel.ι (K.homologyπ 1)).hom (boundaryPoint a)) at hb
  change (splitting.degreeDecompositionIso 1).inv.hom
    (degreeInl.hom (homologyInr.hom (classPoint b))) =
      (splitting.homologyInclusionComponent 1).hom (classPoint b) at hh
  change (splitting.degreeDecompositionIso 1).inv.hom
    (outgoingInr.hom (outgoingPoint c)) =
      (splitting.outgoingCokernelSection 1).hom (outgoingPoint c) at ho
  change (splitting.degreeDecompositionIso 1).inv.hom
    (degreeInl.hom (boundaryInl.hom (boundaryPoint a) + homologyInr.hom (classPoint b)) +
      outgoingInr.hom (outgoingPoint c)) = _
  let e := splitting.degreeDecompositionIso 1
  calc
    _ = e.inv.hom (degreeInl.hom (boundaryInl.hom (boundaryPoint a))) +
          e.inv.hom (degreeInl.hom (homologyInr.hom (classPoint b))) +
          e.inv.hom (outgoingInr.hom (outgoingPoint c)) := by
      rw [e.inv.hom.map_add, degreeInl.hom.map_add, e.inv.hom.map_add]
    _ = (a, (b, c)) := by
      rw [hb, hh, ho]
      rw [boundaryPoint_inclusion, classPoint_inclusion, outgoingPoint_section]
      change ((a, (0, 0)) + (0, (b, 0))) + (0, (0, c)) = (a, (b, c))
      apply Prod.ext
      · change (a + 0) + 0 = a
        simp only [add_zero]
      · apply Prod.ext
        · change (0 + b) + 0 = b
          simp only [zero_add, add_zero]
        · change (0 + 0) + c = c
          simp only [zero_add]

example : (splitting.degreeDecompositionIso 1).inv.hom (degreeCoordinates 3 7 11) =
    ((3, (7, 11)) : K.X 1) := degreeCoordinates_inverse 3 7 11

example : (splitting.degreeDecompositionIso 1).hom.hom ((3, (7, 11)) : K.X 1) =
    degreeCoordinates 3 7 11 := by
  have h := degreeCoordinates_inverse 3 7 11
  have hi := ConcreteCategory.congr_hom (splitting.degreeDecompositionIso 1).inv_hom_id
    (degreeCoordinates 3 7 11)
  change (splitting.degreeDecompositionIso 1).hom.hom
    ((splitting.degreeDecompositionIso 1).inv.hom (degreeCoordinates 3 7 11)) =
      degreeCoordinates 3 7 11 at hi
  rw [h] at hi
  exact hi

example :
    degreeFst.hom
      (degreeCoordinates 3 7 11) =
      boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7) := by
  have hf := ConcreteCategory.congr_hom
    (biprod.inl_fst :
      (biprod.inl : BoundaryHomology ⟶ Degree) ≫
        (biprod.fst : Degree ⟶ BoundaryHomology) = 𝟙 BoundaryHomology)
    (boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7))
  have hg := ConcreteCategory.congr_hom
    (biprod.inr_fst : (biprod.inr : Outgoing ⟶ Degree) ≫
      (biprod.fst : Degree ⟶ BoundaryHomology) = 0)
    (outgoingPoint 11)
  change degreeFst.hom
    (degreeInl.hom (boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7)) +
      outgoingInr.hom (outgoingPoint 11)) = _
  change degreeFst.hom (degreeInl.hom
    (boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7))) =
      boundaryInl.hom (boundaryPoint 3) + homologyInr.hom (classPoint 7) at hf
  change degreeFst.hom (outgoingInr.hom (outgoingPoint 11)) = 0 at hg
  rw [degreeFst.hom.map_add, hf, hg, add_zero]

end CanonicalDegree

section CanonicalTerm

local instance instCyclesOutgoingBiproduct :
    HasBinaryBiproduct (K.cycles 1) Outgoing :=
  splitting.hasCyclesOutgoingBiproduct 1

private abbrev TermCoordinates : MC := K.cycles 1 ⊞ Outgoing
private abbrev termCyclesInl : K.cycles 1 ⟶ TermCoordinates := biprod.inl
private abbrev termOutgoingInr : Outgoing ⟶ TermCoordinates := biprod.inr

example : (splitting.termCyclesOutgoingIso 1).inv.hom
    (termCyclesInl.hom (cyclePoint 3 7) + termOutgoingInr.hom (outgoingPoint 11)) =
      ((3, (7, 11)) : K.X 1) := by
  have hc := ConcreteCategory.congr_hom (splitting.termCyclesOutgoingIso_inl_inv 1)
    (cyclePoint 3 7)
  have ho := ConcreteCategory.congr_hom (splitting.termCyclesOutgoingIso_inr_inv 1)
    (outgoingPoint 11)
  change (splitting.termCyclesOutgoingIso 1).inv.hom
    (termCyclesInl.hom (cyclePoint 3 7)) = (K.iCycles 1).hom (cyclePoint 3 7) at hc
  change (splitting.termCyclesOutgoingIso 1).inv.hom
    (termOutgoingInr.hom (outgoingPoint 11)) =
      (splitting.outgoingCokernelSection 1).hom (outgoingPoint 11) at ho
  rw [(splitting.termCyclesOutgoingIso 1).inv.hom.map_add, hc, ho,
    cyclePoint_inclusion, outgoingPoint_section]
  change ((3, (7, 0)) : ℚ × (ℚ × ℚ)) + (0, (0, 11)) = (3, (7, 11))
  ext <;> simp

end CanonicalTerm

private abbrev ImageHomology : MC := CanonicalIncomingImage ⊞ K.homology 1
private abbrev ImageDegree : MC := ImageHomology ⊞ CanonicalOutgoingImage
private abbrev imageBoundaryInl : CanonicalIncomingImage ⟶ ImageHomology := biprod.inl
private abbrev imageHomologyInr : K.homology 1 ⟶ ImageHomology := biprod.inr
private abbrev imageDegreeInl : ImageHomology ⟶ ImageDegree := biprod.inl
private abbrev imageOutgoingInr : CanonicalOutgoingImage ⟶ ImageDegree := biprod.inr

private def imageCoordinates (a b c : ℚ) :
    ImageDegree :=
  imageDegreeInl.hom
    (imageBoundaryInl.hom (incomingImageIso.hom.hom (boundaryImagePoint a)) +
      imageHomologyInr.hom (classPoint b)) +
    imageOutgoingInr.hom (outgoingImageIso.hom.hom (outgoingImagePoint c))

private theorem imageCoordinates_inverse (a b c : ℚ) :
    (splitting.imageDegreeDecompositionIso 1).inv.hom (imageCoordinates a b c) =
      (a, (b, c)) := by
  have hb := ConcreteCategory.congr_hom
    (splitting.imageDegreeDecompositionIso_boundary_inv 1)
      (incomingImageIso.hom.hom (boundaryImagePoint a))
  have hh := ConcreteCategory.congr_hom
    (splitting.imageDegreeDecompositionIso_homology_inv 1) (classPoint b)
  have ho := ConcreteCategory.congr_hom
    (splitting.imageDegreeDecompositionIso_outgoing_inv 1)
      (outgoingImageIso.hom.hom (outgoingImagePoint c))
  change (splitting.imageDegreeDecompositionIso 1).inv.hom
    (imageDegreeInl.hom (imageBoundaryInl.hom (incomingImageIso.hom.hom (boundaryImagePoint a)))) =
      (Abelian.image.ι (K.d ((ComplexShape.down ℕ).prev 1) 1)).hom
        (incomingImageIso.hom.hom (boundaryImagePoint a)) at hb
  change (splitting.imageDegreeDecompositionIso 1).inv.hom
    (imageDegreeInl.hom (imageHomologyInr.hom (classPoint b))) =
      (splitting.homologyInclusionComponent 1).hom (classPoint b) at hh
  change (splitting.imageDegreeDecompositionIso 1).inv.hom
    (imageOutgoingInr.hom (outgoingImageIso.hom.hom (outgoingImagePoint c))) =
      (splitting.outgoingCokernelSection 1).hom
        (outgoingComparison.hom (outgoingImageIso.hom.hom (outgoingImagePoint c))) at ho
  change (splitting.imageDegreeDecompositionIso 1).inv.hom
    (imageDegreeInl.hom
      (imageBoundaryInl.hom (incomingImageIso.hom.hom (boundaryImagePoint a)) +
        imageHomologyInr.hom (classPoint b)) +
      imageOutgoingInr.hom (outgoingImageIso.hom.hom (outgoingImagePoint c))) = _
  let e := splitting.imageDegreeDecompositionIso 1
  calc
    _ = e.inv.hom (imageDegreeInl.hom
          (imageBoundaryInl.hom (incomingImageIso.hom.hom (boundaryImagePoint a)))) +
          e.inv.hom (imageDegreeInl.hom (imageHomologyInr.hom (classPoint b))) +
          e.inv.hom (imageOutgoingInr.hom (outgoingImageIso.hom.hom (outgoingImagePoint c))) := by
      rw [e.inv.hom.map_add, imageDegreeInl.hom.map_add, e.inv.hom.map_add]
    _ = (a, (b, c)) := by
      rw [hb, hh, ho]
      have hb' := ConcreteCategory.congr_hom incomingImageIso_inclusion (boundaryImagePoint a)
      change (Abelian.image.ι (K.d ((ComplexShape.down ℕ).prev 1) 1)).hom
        (incomingImageIso.hom.hom (boundaryImagePoint a)) =
          (Abelian.image.ι (K.d 2 1)).hom (boundaryImagePoint a) at hb'
      rw [hb', boundaryImagePoint_inclusion, classPoint_inclusion, outgoingImagePoint_quotient,
        outgoingPoint_section]
      change ((a, (0, 0)) + (0, (b, 0))) + (0, (0, c)) = (a, (b, c))
      apply Prod.ext
      · change (a + 0) + 0 = a
        simp only [add_zero]
      · apply Prod.ext
        · change (0 + b) + 0 = b
          simp only [zero_add, add_zero]
        · change (0 + 0) + c = c
          simp only [zero_add]

-- The raw homotopy component is fixed before its native null-homotopic map is used.
private def correctionFamily : ∀ i j : ℕ, K.X i ⟶ K.X j
  | 1, 2 => -middleProjection
  | _, _ => 0

private theorem correctionFamily_zero (i j : ℕ)
    (hij : ¬ (ComplexShape.down ℕ).Rel j i) : correctionFamily i j = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
          cases j with
          | zero => exact False.elim (hij (by decide))
          | succ j => rfl
    | succ i => rfl

private def shear : K ⟶ K := 𝟙 K - Homotopy.nullHomotopicMap correctionFamily

private def identityShearHomotopy : Homotopy (𝟙 K) shear where
  hom := correctionFamily
  zero := correctionFamily_zero
  comm i := by
    change (𝟙 (K.X i) : K.X i ⟶ K.X i) =
      dNext i correctionFamily + prevD i correctionFamily +
        (𝟙 (K.X i) - (dNext i correctionFamily + prevD i correctionFamily))
    abel

private theorem shear_middle (x : K.X 1) : shear.f 1 x = (x.1 + x.2.1, (x.2.1, x.2.2)) := by
  change (𝟙 (K.X 1) - (Homotopy.nullHomotopicMap correctionFamily).f 1).hom x = _
  rw [ChainComplex.nullHomotopicMap_f_succ correctionFamily 0, d10, d21]
  rcases x with ⟨a, b, c⟩
  change (a, (b, c)) - (0 + (-b, (0, 0))) = (a + b, (b, c))
  ext <;> simp [sub_neg_eq_add]

private theorem shear_two : shear.f 2 = 𝟙 (K.X 2) := by
  change 𝟙 (K.X 2) - (Homotopy.nullHomotopicMap correctionFamily).f 2 = _
  rw [ChainComplex.nullHomotopicMap_f_succ correctionFamily 1, d21]
  have hd : K.d 3 2 = 0 := ChainComplex.of_d X differential 2
  rw [hd]
  change 𝟙 (K.X 2) - (incoming ≫ (-middleProjection) + 0 ≫ 0) = _
  have hz : incoming ≫ (-middleProjection) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change -(0 : ℚ) = 0
    exact neg_zero
  rw [hz, zero_comp, add_zero, sub_zero]

private def retractHomotopy : Homotopy (𝟙 K) ((𝟙 K) ≫ shear) := by
  simpa only [Category.id_comp] using identityShearHomotopy

private def shearEquivalence : HomotopyEquiv K K where
  hom := shear
  inv := 𝟙 K
  homotopyHomInvId := by
    simpa only [Category.comp_id] using identityShearHomotopy.symm
  homotopyInvHomId := by
    simpa only [Category.id_comp] using identityShearHomotopy.symm

private theorem retractInverse_value :
    ((splitting.ofHomotopyRetract (𝟙 K) shear retractHomotopy).hom 1 2).hom
      ((3, (7, 11)) : K.X 1) = (-4 : ℚ) := by
  rw [Splitting.ofHomotopyRetract_hom]
  change ((-middleProjection) + (𝟙 (K.X 1)) ≫ incomingInverse ≫ shear.f 2).hom
    ((3, (7, 11)) : K.X 1) = (-4 : ℚ)
  simp only [shear_two, Category.id_comp, Category.comp_id]
  change -(7 : ℚ) + 3 = -4
  norm_num

private theorem equivalenceInverse_value :
    ((splitting.ofHomotopyEquiv shearEquivalence).hom 1 2).hom
      ((3, (7, 11)) : K.X 1) = (-4 : ℚ) := by
  rw [Splitting.ofHomotopyEquiv_hom]
  change (-(-(-middleProjection)) + (𝟙 (K.X 1)) ≫ incomingInverse ≫ shear.f 2).hom
    ((3, (7, 11)) : K.X 1) = (-4 : ℚ)
  simp only [shear_two, Category.id_comp, Category.comp_id, neg_neg]
  change -(7 : ℚ) + 3 = -4
  norm_num

example : boundaryPoint 1 ≠ 0 := boundaryPoint_nonzero

example : classPoint 1 ≠ 0 := classPoint_nonzero

example : outgoingPoint 1 ≠ 0 := outgoingPoint_nonzero

example : boundaryImagePoint 1 ≠ 0 := boundaryImagePoint_nonzero

example : outgoingImagePoint 1 ≠ 0 := outgoingImagePoint_nonzero

example : (splitting.imageDegreeDecompositionIso 1).inv.hom (imageCoordinates 3 7 11) =
    ((3, (7, 11)) : K.X 1) := imageCoordinates_inverse 3 7 11

example : (splitting.imageDegreeDecompositionIso 1).hom.hom ((3, (7, 11)) : K.X 1) =
    imageCoordinates 3 7 11 := by
  have h := imageCoordinates_inverse 3 7 11
  have hi := ConcreteCategory.congr_hom (splitting.imageDegreeDecompositionIso 1).inv_hom_id
    (imageCoordinates 3 7 11)
  change (splitting.imageDegreeDecompositionIso 1).hom.hom
    ((splitting.imageDegreeDecompositionIso 1).inv.hom (imageCoordinates 3 7 11)) =
      imageCoordinates 3 7 11 at hi
  rw [h] at hi
  exact hi

example : shear.f 1 ((3, (7, 11)) : K.X 1) = (10, (7, 11)) := by
  rw [shear_middle]
  norm_num

example : shear ≠ 𝟙 K := by
  intro h
  have hf := congrArg (fun f : K ⟶ K => f.f 1 ((0, (1, 0)) : K.X 1)) h
  rw [shear_middle] at hf
  have hid : (𝟙 K : K ⟶ K).f 1 ((0, (1, 0)) : K.X 1) = ((0, (1, 0)) : K.X 1) := rfl
  have hc := congrArg Prod.fst (hf.trans hid)
  have hc' : (1 : ℚ) = 0 := by simpa only [zero_add] using hc
  exact one_ne_zero hc'

example : identityShearHomotopy.hom 1 2 ((3, (7, 11)) : K.X 1) = (-7 : ℚ) := by
  change (-middleProjection).hom ((3, (7, 11)) : K.X 1) = -7
  rfl

example : (splitting.hom 1 2).hom ((3, (7, 11)) : K.X 1) = (3 : ℚ) := rfl

example :
    ((splitting.ofHomotopyRetract (𝟙 K) shear retractHomotopy).hom 1 2).hom
      ((3, (7, 11)) : K.X 1) = (-4 : ℚ) := retractInverse_value

example :
    ((splitting.ofHomotopyEquiv shearEquivalence).hom 1 2).hom
      ((3, (7, 11)) : K.X 1) = (-4 : ℚ) := equivalenceInverse_value

example :
    ((splitting.ofHomotopyRetract (𝟙 K) shear retractHomotopy).hom 1 2).hom
      ((3, (7, 11)) : K.X 1) ≠ (10 : ℚ) := by
  rw [retractInverse_value]
  exact (by decide : (-4 : ℚ) ≠ 10)

end SplitComplexReviewClients.NonzeroDegreeDecomposition

end

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace SplitComplexReviewClients.ConcreteHomotopyDegree

open scoped ZeroObject

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev down := ComplexShape.down ℕ
private abbrev K : ChainComplex C ℕ := (HomologicalComplex.single C down 0).obj Q
private abbrev L : ChainComplex C ℕ := (HomologicalComplex.single C down 1).obj Q
private abbrev eK : K.X 0 ≅ Q := HomologicalComplex.singleObjXSelf down 0 Q
private abbrev eL : L.X 1 ≅ Q := HomologicalComplex.singleObjXSelf down 1 Q
private abbrev triple : Q ⟶ Q := (3 : ℚ) • 𝟙 Q

private lemma K_d_zero (i j : ℕ) : K.d i j = 0 :=
  HomologicalComplex.single_obj_d down 0 Q i j
private lemma L_d_zero (i j : ℕ) : L.d i j = 0 :=
  HomologicalComplex.single_obj_d down 1 Q i j

private def component (i j : ℕ) : K.X i ⟶ L.X j := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 1
    · subst j
      exact eK.hom ≫ triple ≫ eL.inv
    · exact 0
  · exact 0

private def H : Homotopy (0 : K ⟶ L) (0 : K ⟶ L) where
  hom := component
  zero i j hij := by
    dsimp only [component]
    split_ifs with hi hj
    · subst i
      subst j
      exact (hij (by rfl)).elim
    · subst i
      rfl
    · rfl
  comm i := by
    dsimp only [_root_.dNext, _root_.prevD] <;>
      simp only [HomologicalComplex.zero_f, K_d_zero, L_d_zero, zero_comp, comp_zero,
        zero_add, add_zero]
    change (0 : K.X i ⟶ L.X i) = 0 + 0
    exact (zero_add (0 : K.X i ⟶ L.X i)).symm

private lemma H01 : H.hom 0 1 = eK.hom ≫ triple ≫ eL.inv := by
  simp [H, component]

private def sourcePoint : K.X 0 := eK.inv.hom (1 : ℚ)
private def targetPoint : L.X 1 := eL.inv.hom (1 : ℚ)
private lemma source_cycle : (K.sc 0).g sourcePoint = 0 := by
  change (K.d 0 (down.next 0)).hom sourcePoint = 0
  rw [K_d_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
private lemma target_cycle : (L.sc 1).g targetPoint = 0 := by
  change (L.d 1 (down.next 1)).hom targetPoint = 0
  rw [L_d_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

private def sourceClass : K.homology 0 := moduleCatCycleClass K 0 sourcePoint source_cycle
private def targetClass : L.homology 1 := moduleCatCycleClass L 1 targetPoint target_cycle
private abbrev sourceDecoder : K.homology 0 ⟶ Q :=
  (zeroDifferentialHomologyIso K 0 K_d_zero).hom ≫ eK.hom
private abbrev targetDecoder : L.homology 1 ⟶ Q :=
  (zeroDifferentialHomologyIso L 1 L_d_zero).hom ≫ eL.hom

private lemma class_coordinate (M : ChainComplex C ℕ) (i : ℕ) [M.HasHomology i]
    (hz : ∀ a b, M.d a b = 0) (x : M.X i) (hx : (M.sc i).g x = 0) :
    (zeroDifferentialHomologyIso M i hz).hom.hom (moduleCatCycleClass M i x hx) = x := by
  let z : M.X i ⟶ M.homology i := zeroDifferentialClassMap M i hz
  let e : M.homology i ≅ M.X i := zeroDifferentialHomologyIso M i hz
  have hm : z ≫ e.hom = 𝟙 (M.X i) := zeroDifferentialClassMap_homologyIso M i hz
  have hv : e.hom.hom (z.hom x) = x := by
    exact ConcreteCategory.congr_hom hm x
  have hc : z.hom x = moduleCatCycleClass M i x hx :=
    zeroDifferentialClassMap_eq_moduleCatCycleClass M i hz x
  exact (congrArg e.hom.hom hc).symm.trans hv

private lemma source_value : sourceDecoder.hom sourceClass = 1 := by
  have hc : (zeroDifferentialHomologyIso K 0 K_d_zero).hom.hom sourceClass = sourcePoint :=
    class_coordinate K 0 K_d_zero sourcePoint source_cycle
  have hu : eK.hom.hom sourcePoint = (1 : Q) := by
    have h := ConcreteCategory.congr_hom eK.inv_hom_id (1 : Q)
    change eK.hom.hom sourcePoint = (1 : Q) at h
    exact h
  change eK.hom.hom ((zeroDifferentialHomologyIso K 0 K_d_zero).hom.hom sourceClass) = 1
  exact (congrArg eK.hom.hom hc).trans hu
private lemma target_value : targetDecoder.hom targetClass = 1 := by
  have hc : (zeroDifferentialHomologyIso L 1 L_d_zero).hom.hom targetClass = targetPoint :=
    class_coordinate L 1 L_d_zero targetPoint target_cycle
  have hu : eL.hom.hom targetPoint = (1 : Q) := by
    have h := ConcreteCategory.congr_hom eL.inv_hom_id (1 : Q)
    change eL.hom.hom targetPoint = (1 : Q) at h
    exact h
  change eL.hom.hom ((zeroDifferentialHomologyIso L 1 L_d_zero).hom.hom targetClass) = 1
  exact (congrArg eL.hom.hom hc).trans hu

private lemma H_source_point : H.hom 0 1 sourcePoint = (3 : ℚ) • targetPoint := by
  have hm : H.hom 0 1 sourcePoint =
      eL.inv.hom (triple.hom (eK.hom.hom sourcePoint)) :=
    ConcreteCategory.congr_hom H01 sourcePoint
  have he : eK.hom.hom sourcePoint = (1 : Q) := by
    have h := ConcreteCategory.congr_hom eK.inv_hom_id (1 : Q)
    change eK.hom.hom sourcePoint = (1 : Q) at h
    exact h
  have ht : triple.hom (1 : Q) = (3 : ℚ) • (1 : Q) := rfl
  calc
    H.hom 0 1 sourcePoint = eL.inv.hom (triple.hom (eK.hom.hom sourcePoint)) := hm
    _ = eL.inv.hom (triple.hom (1 : Q)) :=
      congrArg (fun z : Q => eL.inv.hom (triple.hom z)) he
    _ = eL.inv.hom ((3 : ℚ) • (1 : Q)) := congrArg eL.inv.hom ht
    _ = (3 : ℚ) • eL.inv.hom (1 : Q) := eL.inv.hom.map_smul (3 : ℚ) (1 : Q)
    _ = (3 : ℚ) • targetPoint := rfl

private lemma actual_degree_map : H.homologyDegreeMap (show down.Rel 1 0 from rfl)
    sourceClass = (3 : ℚ) • targetClass := by
  have h := H.homologyDegreeMap_moduleCatCycleClass (i := 0) (j := 1)
    (show down.Rel 1 0 from rfl) sourcePoint source_cycle
  change H.homologyDegreeMap (show down.Rel 1 0 from rfl) sourceClass =
    moduleCatCycleClass L 1 (H.hom 0 1 sourcePoint) _ at h
  rw [H_source_point] at h
  exact h.trans (moduleCatCycleClass_smul L 1 (3 : ℚ) targetPoint target_cycle)

/-- Both independently constructed unit classes are nonzero in their native homology. -/
example : sourceDecoder.hom sourceClass = 1 ∧ targetDecoder.hom targetClass = 1 ∧
    sourceClass ≠ 0 ∧ targetClass ≠ 0 := by
  refine ⟨source_value, target_value, ?_, ?_⟩
  · intro h
    have hv := source_value
    rw [h, sourceDecoder.hom.map_zero] at hv
    exact zero_ne_one hv
  · intro h
    have hv := target_value
    rw [h, targetDecoder.hom.map_zero] at hv
    exact zero_ne_one hv

/-- The public concrete homotopy class formula computes the nonzero degree map as three. -/
example : targetDecoder.hom
    (H.homologyDegreeMap (show down.Rel 1 0 from rfl) sourceClass) = 3 ∧
      H.homologyDegreeMap (show down.Rel 1 0 from rfl) sourceClass ≠ 0 := by
  have hv : targetDecoder.hom
      (H.homologyDegreeMap (show down.Rel 1 0 from rfl) sourceClass) = 3 := by
    rw [actual_degree_map]
    calc
      targetDecoder.hom ((3 : ℚ) • targetClass) =
          (3 : ℚ) • targetDecoder.hom targetClass :=
        targetDecoder.hom.map_smul (3 : ℚ) targetClass
      _ = (3 : ℚ) • (1 : Q) := congrArg (fun z : Q => (3 : ℚ) • z) target_value
      _ = 3 := by norm_num
  refine ⟨hv, ?_⟩
  intro h
  rw [h, targetDecoder.hom.map_zero] at hv
  exact (by norm_num : (0 : ℚ) ≠ 3) hv

/-- The all-index component-cycle theorem also covers an off-relation zero component. -/
example : H.hom 0 0 sourcePoint = 0 ∧ (L.sc 0).g (H.hom 0 0 sourcePoint) = 0 := by
  refine ⟨?_, H.moduleCat_component_cycle (i := 0) (j := 0) sourcePoint source_cycle⟩
  have hz : H.hom 0 0 = (0 : K.X 0 ⟶ L.X 0) := H.zero 0 0 (by simp)
  have hv : (H.hom 0 0).hom sourcePoint =
      (0 : K.X 0 ⟶ L.X 0).hom sourcePoint :=
    congrArg (fun f : K.X 0 ⟶ L.X 0 => f.hom sourcePoint) hz
  have hzero : (0 : K.X 0 ⟶ L.X 0).hom sourcePoint = 0 := by
    simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  exact hv.trans hzero

end SplitComplexReviewClients.ConcreteHomotopyDegree

end
