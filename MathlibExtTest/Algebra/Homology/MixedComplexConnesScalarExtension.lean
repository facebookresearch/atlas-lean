/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.ConnesCoordinates
public import MathlibExt.Algebra.Homology.MixedComplex.ConnesPeriodicityComparison
public import MathlibExt.Algebra.Category.ModuleCat.AdditiveChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# A new positive Connes class after nonflat scalar extension

The original integral complex has differential 2 in degrees 1→0, zero
remaining differentials and zero B. Its actual Connes homology in degree
one is zero. Over A=(ZMod 2)[X], that differential vanishes, and the standard
degree-one Connes class is read as one by an independent native decoder.
The chain comparison is an isomorphism; no homology-preservation premise
is supplied to scalar extension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open CategoryTheory.Preadditive HomologicalComplex
open scoped TensorProduct ChangeOfRings

namespace MixedComplexConnesScalarExtensionTests

abbrev A := Polynomial (ZMod 2)
def scalarMap : ℤ →+* A := Int.castRingHom A
abbrev extend := ModuleCat.extendScalars scalarMap
abbrev ZV := ModuleCat.of ℤ ℤ
abbrev AV := ModuleCat.of A A

def chain : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of (fun _ => ZV)
    (fun n => if n = 0 then (2 : ℤ) • 𝟙 ZV else 0) (by intro n; simp)

def M : MixedComplex (ModuleCat ℤ) where
  underlying := chain
  B _ := 0
  B_sq _ := by simp
  B_b_zero := by simp
  anticomm _ := by simp

theorem original_d_step (n : ℕ) :
    M.underlying.d (n + 1) n = if n = 0 then (2 : ℤ) • 𝟙 ZV else 0 := by
  simp only [M, chain, ChainComplex.of_d]

theorem original_d_one_mono : Mono (M.underlying.d 1 0) := by
  rw [original_d_step]
  simp only [if_pos rfl]
  apply (ModuleCat.mono_iff_injective _).2
  intro x y h
  change (2 : ℤ) * x = 2 * y at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h

abbrev EM := extend.mapMixedComplexObj M
abbrev T := EM.connesTotal

/-- Native scalar extension kills the original differential by balancing
the integer scalar onto the actual restricted A factor. -/
theorem extend_original_d_one_zero : extend.map (M.underlying.d 1 0) = 0 := by
  rw [original_d_step]
  simp only [if_pos rfl]
  apply ModuleCat.ExtendScalars.hom_ext scalarMap
  intro m
  rw [ModuleCat.ExtendScalars.map_tmul]
  change (1 : A) ⊗ₜ[ℤ,scalarMap] ((2 : ℤ) • m) = 0
  rw [← TensorProduct.smul_tmul]
  have hz : (2 : ℤ) •
      (1 : (ModuleCat.restrictScalars scalarMap).obj (ModuleCat.of A A)) = 0 := by
    rw [ModuleCat.restrictScalars.smul_def]
    norm_num [scalarMap]
  rw [hz, TensorProduct.zero_tmul]

theorem extended_d_zero (i j : ℕ) : EM.underlying.d i j = 0 := by
  change extend.map (M.underlying.d i j) = 0
  by_cases hij : i = j + 1
  · subst i
    rw [original_d_step]
    by_cases hj : j = 0
    · subst j
      simpa only [original_d_step, if_pos rfl] using extend_original_d_one_zero
    · rw [if_neg hj, extend.map_zero]
  · rw [M.underlying.shape i j (by change ¬ j + 1 = i; omega), extend.map_zero]

theorem extended_B_zero (n : ℕ) : EM.B n = 0 := by
  change extend.map (0 : ZV ⟶ ZV) = 0
  exact extend.map_zero _ _

theorem extended_connes_d_zero (i j : ℕ) : T.d i j = 0 :=
  EM.connesTotal_d_eq_zero_of_operators_eq_zero extended_d_zero extended_B_zero i j

/-- The original Connes degree-one differential is mono in its actual
degree-zero and degree-one native coordinates. -/
theorem original_connes_d_one_mono : Mono (M.connesTotal.d 1 0) := by
  haveI := original_d_one_mono
  haveI : Mono (M.connesTotal.d 1 0 ≫ M.connesDegreeZeroIso.inv) := by
    rw [M.connes_d_connesDegreeZeroIso_inv]
    infer_instance
  exact mono_of_mono _ M.connesDegreeZeroIso.inv

/-- The actual original Connes H1 vanishes because its native cycle
inclusion is killed by a monomorphism. -/
theorem original_connes_H_one_isZero : IsZero (M.connesTotal.homology 1) := by
  let S := M.connesTotal.sc 1
  haveI := original_connes_d_one_mono
  haveI : Mono S.g := by
    change Mono (M.connesTotal.d 1 ((ComplexShape.down ℕ).next 1))
    rw [(ComplexShape.down ℕ).next_eq' (by rfl : (ComplexShape.down ℕ).Rel 1 0)]
    infer_instance
  have hi : S.iCycles = 0 := by
    apply (cancel_mono S.g).1
    rw [S.iCycles_g, zero_comp]
  have hc : IsZero S.cycles := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono S.iCycles).1
    simp only [hi, comp_zero]
  have hπ : S.homologyπ = 0 := hc.eq_of_src _ _
  change IsZero S.homology
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi S.homologyπ).1
  simp only [hπ, zero_comp]

def unitTensor : EM.underlying.X 1 := (1 : A) ⊗ₜ[ℤ,scalarMap] (1 : ℤ)

/-- The native scalar-unit decoder is independent of the Connes comparison. -/
def scalarReader : EM.underlying.X 1 ⟶ AV := by
  letI : Algebra ℤ A := scalarMap.toAlgebra
  exact ModuleCat.ofHom (AlgebraTensorModule.rid ℤ A A).toLinearMap

def reader : T.X 1 ⟶ AV := EM.connesSummandProjection 0 1 1 1 rfl rfl ≫ scalarReader

def cycleMap : EM.underlying.X 1 ⟶ T.cycles 1 :=
  (T.sc 1).liftCycles (EM.connesSummandι 0 1 1 1 rfl rfl) (by
    change EM.connesSummandι 0 1 1 1 rfl rfl ≫ T.d 1 ((ComplexShape.down ℕ).next 1) = 0
    rw [extended_connes_d_zero, comp_zero])

def classMap : EM.underlying.X 1 ⟶ T.homology 1 := cycleMap ≫ T.homologyπ 1
def positiveConnesClass : T.homology 1 := classMap unitTensor

/-- The independent coordinate reader descends through the actual native
homology projection because actual incoming boundaries vanish. -/
def decoder : T.homology 1 ⟶ AV :=
  (T.sc 1).descHomology (T.iCycles 1 ≫ reader) (by
    change (T.sc 1).toCycles ≫ (T.sc 1).iCycles ≫ reader = 0
    rw [← Category.assoc, ShortComplex.toCycles_i]
    change T.d ((ComplexShape.down ℕ).prev 1) 1 ≫ reader = 0
    rw [extended_connes_d_zero, zero_comp])

theorem classMap_decoder : classMap ≫ decoder = scalarReader := by
  simp only [classMap, decoder, cycleMap, HomologicalComplex.homologyπ, HomologicalComplex.iCycles,
    Category.assoc, ShortComplex.π_descHomology]
  rw [← Category.assoc, ShortComplex.liftCycles_i]
  simp only [reader, Category.assoc, EM.connesSummandι_projection_assoc, Category.id_comp]

/-- The mapped original degree-one unit, in the original native total source. -/
def mappedOriginalOne : extend.obj (M.connesTotal.X 1) :=
  (1 : A) ⊗ₜ[ℤ,scalarMap] ((M.connesSummandι 0 1 1 1 rfl rfl) (1 : ℤ))

/-- The actual chain comparison carries the mapped original unit to the
original standard unit in the mapped Connes total. -/
theorem connesMapTotalIso_one :
    (MixedComplex.connesMapTotalIso extend M).hom.f 1 mappedOriginalOne =
      (EM.connesSummandι 0 1 1 1 rfl rfl) unitTensor := by
  have h := MixedComplex.map_connesSummandι_connesMapTotalIso_hom extend M 0 1 1 1 rfl rfl
  have hx := congrArg (fun f => f unitTensor) h
  simpa [unitTensor, mappedOriginalOne, ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul] using hx

theorem decoder_positiveConnesClass : decoder positiveConnesClass = 1 := by
  have h := congrArg (fun f => f unitTensor) classMap_decoder
  letI : Algebra ℤ A := scalarMap.toAlgebra
  simpa [positiveConnesClass, unitTensor, scalarReader, ModuleCat.comp_apply,
    AlgebraTensorModule.rid_tmul] using h

theorem positiveConnesClass_nonzero : positiveConnesClass ≠ 0 := by
  intro h
  have hx := decoder_positiveConnesClass
  rw [h] at hx
  norm_num at hx

theorem extended_connes_H_one_not_isZero : ¬ IsZero (T.homology 1) := by
  intro h
  have hi : 𝟙 (T.homology 1) = 0 := h.eq_of_src _ _
  have hx := congrArg (fun f => f positiveConnesClass) hi
  exact positiveConnesClass_nonzero (by simpa using hx)

/-- The earned chain comparison does not imply a homology/scalar-extension
isomorphism in the absence of homology preservation. -/
theorem no_original_H_one_scalar_iso :
    ¬ Nonempty (T.homology 1 ≅ extend.obj (M.connesTotal.homology 1)) := by
  rintro ⟨e⟩
  have hz : IsZero (extend.obj (M.connesTotal.homology 1)) := original_connes_H_one_isZero.map extend
  exact extended_connes_H_one_not_isZero (hz.of_iso e)

example : (MixedComplex.connesMapTotalIso extend M).hom.f 1 mappedOriginalOne =
    (EM.connesSummandι 0 1 1 1 rfl rfl) unitTensor := connesMapTotalIso_one
example : Mono (M.connesTotal.d 1 0) := original_connes_d_one_mono
example : IsZero (M.connesTotal.homology 1) := original_connes_H_one_isZero
example : EM.underlying.d 1 0 = 0 := extended_d_zero 1 0
example : decoder positiveConnesClass = 1 := decoder_positiveConnesClass
example : positiveConnesClass ≠ 0 := positiveConnesClass_nonzero
example : ¬ Nonempty (T.homology 1 ≅ extend.obj (M.connesTotal.homology 1)) := no_original_H_one_scalar_iso

end MixedComplexConnesScalarExtensionTests
