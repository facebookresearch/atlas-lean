/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalEIntCoefficientComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonzero coefficient values at finite and completed cuts

The input bicomplex is constructed from integer identity disks, with zero
horizontal differential and nonzero vertical differential. Coefficients
are tensoring with rationals followed by a genuine universe lift from
ModuleCat.{0} to ModuleCat.{1}. Coordinates are constructed independently
by native coproduct descent and the original partial-total inclusions.

The examples evaluate raw pure tensors in retained cells, compare distinct
coordinates, and inspect transitions and maps to top. No isomorphism or
numeric outcome is supplied as an input premise.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped TensorProduct

namespace PartialTotalCoefficientValues

abbrev ZModule : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- A vertical identity disk, with independently specified integer cells. -/
def verticalDisk : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun _ => ZModule)
    (fun n => if n = 0 then 𝟙 ZModule else 0) (by
      intro n
      have hn : n + 1 ≠ 0 := by omega
      simp only [hn, ite_false, zero_comp])

/-- Every column has the same nonzero vertical disk; horizontal maps are zero. -/
def diskBicomplex :
    HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun _ => verticalDisk) (fun _ => 0) (by intro n; simp)

/-- Rational coefficients with a larger object and morphism universe. -/
def rationalCoefficients : ModuleCat.{0} ℤ ⥤ ModuleCat.{1} ℤ :=
  (tensoringLeft (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℚ) ⋙
    ModuleCat.uliftFunctor.{1, 0} ℤ

instance : rationalCoefficients.Additive := by
  dsimp only [rationalCoefficients]
  infer_instance

/-- Modulo-two coefficients, also transported to the larger universe. -/
def modTwoCoefficients : ModuleCat.{0} ℤ ⥤ ModuleCat.{1} ℤ :=
  (tensoringLeft (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ (ZMod 2)) ⋙
    ModuleCat.uliftFunctor.{1, 0} ℤ

instance : modTwoCoefficients.Additive := by
  dsimp only [modTwoCoefficients]
  infer_instance

/-- A raw pure-tensor input; it is not inferred from any comparison output. -/
def rationalUnit (r : ℚ) : rationalCoefficients.obj ZModule :=
  ULift.up (r ⊗ₜ[ℤ] (1 : ℤ))

/-- Independent evaluation of a rational pure tensor by the native right unitor. -/
def evaluateRational (x : rationalCoefficients.obj ZModule) : ℚ :=
  TensorProduct.rid ℤ ℚ x.down

@[simp]
theorem evaluateRational_unit (r : ℚ) : evaluateRational (rationalUnit r) = r := by
  simp [evaluateRational, rationalUnit, TensorProduct.rid_tmul]

@[simp]
theorem rationalCoefficients_map_tmul {M N : ModuleCat.{0} ℤ}
    (f : M ⟶ N) (r : ℚ) (x : M) :
    (rationalCoefficients.map f).hom (ULift.up (r ⊗ₜ[ℤ] x)) =
      ULift.up (r ⊗ₜ[ℤ] f.hom x) := rfl

@[simp]
theorem modTwoCoefficients_map_tmul {M N : ModuleCat.{0} ℤ}
    (f : M ⟶ N) (r : ZMod 2) (x : M) :
    (modTwoCoefficients.map f).hom (ULift.up (r ⊗ₜ[ℤ] x)) =
      ULift.up (r ⊗ₜ[ℤ] f.hom x) := rfl

/-- Select a single original total cell by coproduct descent. -/
def totalCoordinate (p q n : ℕ) :
    (diskBicomplex.total (ComplexShape.down ℕ)).X n ⟶ ZModule :=
  diskBicomplex.totalDesc (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n)
    (fun p' q' _ => by
      change ZModule ⟶ ZModule
      exact if p' = p ∧ q' = q then 𝟙 ZModule else 0)

/-- The coordinate value is earned from the literal coproduct inclusion. -/
@[reassoc]
theorem ιTotal_totalCoordinate (p q p' q' n : ℕ) (hn : p' + q' = n) :
    diskBicomplex.ιTotal (ComplexShape.down ℕ) p' q' n hn ≫
        totalCoordinate p q n =
      if p' = p ∧ q' = q then 𝟙 ZModule else 0 := by
  simp only [totalCoordinate, ι_totalDesc]

/-- Read a finite-stage coordinate through its original total inclusion. -/
def partialCoordinate (k p q n : ℕ) : (diskBicomplex.partialTotal k).X n ⟶ ZModule :=
  (diskBicomplex.partialTotalι k).f n ≫ totalCoordinate p q n

/-- The original partial-stage readout is computed without any coefficient comparison. -/
@[reassoc]
theorem partialTotalComponent_partialCoordinate
    (k p q : ℕ) (i : Fin (k + 1)) (q' n : ℕ) (hn : i.1 + q' = n) :
    diskBicomplex.partialTotalComponent k i q' n hn ≫ partialCoordinate k p q n =
      if i.1 = p ∧ q' = q then 𝟙 ZModule else 0 := by
  rw [partialCoordinate, ← Category.assoc,
    partialTotalComponent_comp_partialTotalι, ιTotal_totalCoordinate]

/-- Read a completed finite coordinate through its actual native finite chart. -/
def completedCoordinate (a : ℤ) (ha : 0 ≤ a) (p q n : ℕ) :
    (diskBicomplex.partialTotalEIntFiltration.obj (a : EInt)).X n ⟶ ZModule :=
  (CategoryTheory.Functor.nonnegativeIntObjIso diskBicomplex.partialTotalFunctor a ha).hom.f n ≫
    partialCoordinate a.toNat p q n

/-- Completed original coordinates are independently reduced to their finite ones. -/
@[reassoc]
theorem partialTotalEIntComponent_completedCoordinate
    (a : ℤ) (ha : 0 ≤ a) (p q : ℕ) (i : Fin (a.toNat + 1))
    (q' n : ℕ) (hn : i.1 + q' = n) :
    partialTotalEIntComponent diskBicomplex a ha i q' n hn ≫
        completedCoordinate a ha p q n =
      if i.1 = p ∧ q' = q then 𝟙 ZModule else 0 := by
  let e := (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (CategoryTheory.Functor.nonnegativeIntObjIso diskBicomplex.partialTotalFunctor a ha)
  change (diskBicomplex.partialTotalComponent a.toNat i q' n hn ≫ e.inv) ≫
      e.hom ≫ partialCoordinate a.toNat p q n = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, partialTotalComponent_partialCoordinate]

/-- A retained raw rational cell in the mapped finite stage. -/
def mappedPartialCell (k : ℕ) (i : Fin (k + 1)) (q n : ℕ)
    (hn : i.1 + q = n) (r : ℚ) :
    ((mapBicomplex rationalCoefficients diskBicomplex).partialTotal k).X n :=
  ((mapBicomplex rationalCoefficients diskBicomplex).partialTotalComponent
    k i q n hn).hom (rationalUnit r)

/-- Read an independently constructed coordinate after the canonical finite comparison. -/
def readPartial (k p q n : ℕ)
    (x : ((mapBicomplex rationalCoefficients diskBicomplex).partialTotal k).X n) : ℚ :=
  evaluateRational ((rationalCoefficients.map (partialCoordinate k p q n)).hom
    (((partialTotalCoefficientComparison rationalCoefficients diskBicomplex k).f n).hom x))

/-- The finite readout detects the selected cell, not merely the total object. -/
theorem readPartial_cell (k p q : ℕ) (i : Fin (k + 1)) (q' n : ℕ)
    (hn : i.1 + q' = n) (r : ℚ) :
    readPartial k p q n (mappedPartialCell k i q' n hn r) =
      if i.1 = p ∧ q' = q then r else 0 := by
  have h : (mapBicomplex rationalCoefficients diskBicomplex).partialTotalComponent
      k i q' n hn ≫
        (partialTotalCoefficientComparison rationalCoefficients diskBicomplex k).f n ≫
        rationalCoefficients.map (partialCoordinate k p q n) =
      rationalCoefficients.map (if i.1 = p ∧ q' = q then 𝟙 ZModule else 0) := by
    rw [← Category.assoc, partialTotalCoefficientComparison_cell,
      ← rationalCoefficients.map_comp, partialTotalComponent_partialCoordinate]
  have hv := congrArg (fun f : rationalCoefficients.obj ZModule ⟶
      rationalCoefficients.obj ZModule => evaluateRational (f.hom (rationalUnit r))) h
  by_cases hc : i.1 = p ∧ q' = q
  · simpa [readPartial, mappedPartialCell, hc] using hv
  · simpa [readPartial, mappedPartialCell, hc, evaluateRational] using hv

/-- A raw rational cell in the canonical nonnegative completed stage. -/
def mappedCompletedCell (a : ℤ) (ha : 0 ≤ a) (i : Fin (a.toNat + 1))
    (q n : ℕ) (hn : i.1 + q = n) (r : ℚ) :
    ((mapBicomplex rationalCoefficients diskBicomplex).partialTotalEIntFiltration.obj
      (a : EInt)).X n :=
  (partialTotalEIntComponent (mapBicomplex rationalCoefficients diskBicomplex)
    a ha i q n hn).hom (rationalUnit r)

/-- Read a canonical completed coordinate after its coefficient comparison. -/
def readCompleted (a : ℤ) (ha : 0 ≤ a) (p q n : ℕ)
    (x : ((mapBicomplex rationalCoefficients diskBicomplex).partialTotalEIntFiltration.obj
      (a : EInt)).X n) : ℚ :=
  evaluateRational ((rationalCoefficients.map (completedCoordinate a ha p q n)).hom
    (((partialTotalEIntCoefficientComparison rationalCoefficients diskBicomplex
      (a : EInt)).f n).hom x))

/-- The completed readout retains the same raw cell and its coordinate. -/
theorem readCompleted_cell (a : ℤ) (ha : 0 ≤ a) (p q : ℕ)
    (i : Fin (a.toNat + 1)) (q' n : ℕ) (hn : i.1 + q' = n) (r : ℚ) :
    readCompleted a ha p q n (mappedCompletedCell a ha i q' n hn r) =
      if i.1 = p ∧ q' = q then r else 0 := by
  have h : partialTotalEIntComponent (mapBicomplex rationalCoefficients diskBicomplex)
      a ha i q' n hn ≫
        (partialTotalEIntCoefficientComparison rationalCoefficients diskBicomplex
          (a : EInt)).f n ≫
        rationalCoefficients.map (completedCoordinate a ha p q n) =
      rationalCoefficients.map (if i.1 = p ∧ q' = q then 𝟙 ZModule else 0) := by
    rw [← Category.assoc, partialTotalEIntCoefficientComparison_cell,
      ← rationalCoefficients.map_comp, partialTotalEIntComponent_completedCoordinate]
  have hv := congrArg (fun f : rationalCoefficients.obj ZModule ⟶
      rationalCoefficients.obj ZModule => evaluateRational (f.hom (rationalUnit r))) h
  by_cases hc : i.1 = p ∧ q' = q
  · simpa [readCompleted, mappedCompletedCell, hc] using hv
  · simpa [readCompleted, mappedCompletedCell, hc, evaluateRational] using hv

example : readPartial 0 0 1 1 (mappedPartialCell 0 ⟨0, by omega⟩ 1 1 rfl 7) = 7 := by
  rw [readPartial_cell]
  norm_num

example : readPartial 1 1 0 1 (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2) = 2 := by
  rw [readPartial_cell]
  norm_num

example : readPartial 1 0 1 1 (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2) = 0 := by
  rw [readPartial_cell]
  norm_num

example : readPartial 1 1 0 1 (mappedPartialCell 1 ⟨0, by omega⟩ 1 1 rfl 7) = 0 := by
  rw [readPartial_cell]
  norm_num

example : readCompleted 1 (by omega) 1 0 1
    (mappedCompletedCell 1 (by omega) ⟨1, by omega⟩ 0 1 rfl 2) = 2 := by
  rw [readCompleted_cell]
  norm_num

example : readCompleted 1 (by omega) 0 1 1
    (mappedCompletedCell 1 (by omega) ⟨1, by omega⟩ 0 1 rfl 2) = 0 := by
  rw [readCompleted_cell]
  norm_num

/-- The larger-stage value is earned along the actual transition from cut one. -/
example : readPartial 2 1 0 1
    ((((mapBicomplex rationalCoefficients diskBicomplex).partialTotalMap
      (show 1 ≤ 2 by omega)).f 1).hom
      (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2)) = 2 := by
  have h := (mapBicomplex rationalCoefficients diskBicomplex).
    partialTotalComponent_partialTotalMap (show 1 ≤ 2 by omega)
      (⟨1, by omega⟩ : Fin 2) 0 1 rfl
  have hv := congrArg (fun f => f.hom (rationalUnit 2)) h
  simp only [ModuleCat.comp_apply] at hv
  change readPartial 2 1 0 1 _ = 2
  rw [hv]
  rw [readPartial_cell]
  norm_num

/-- A second path retains column zero's independently chosen value. -/
example : readPartial 1 0 1 1
    ((((mapBicomplex rationalCoefficients diskBicomplex).partialTotalMap
      (show 0 ≤ 1 by omega)).f 1).hom
      (mappedPartialCell 0 ⟨0, by omega⟩ 1 1 rfl 7)) = 7 := by
  have h := (mapBicomplex rationalCoefficients diskBicomplex).
    partialTotalComponent_partialTotalMap (show 0 ≤ 1 by omega)
      (⟨0, by omega⟩ : Fin 1) 1 1 rfl
  have hv := congrArg (fun f => f.hom (rationalUnit 7)) h
  simp only [ModuleCat.comp_apply] at hv
  change readPartial 1 0 1 1 _ = 7
  rw [hv, readPartial_cell]
  norm_num

/-- Read a rational total coordinate after the canonical total comparison. -/
def readTotal (p q n : ℕ)
    (x : ((mapBicomplex rationalCoefficients diskBicomplex).total
      (ComplexShape.down ℕ)).X n) : ℚ :=
  evaluateRational ((rationalCoefficients.map (totalCoordinate p q n)).hom
    ((totalCoefficientComparisonX rationalCoefficients (ComplexShape.down ℕ)
      diskBicomplex n).hom x))

/-- A total readout retains the original cell; it does not pick an arbitrary equivalent total. -/
theorem readTotal_cell (p q p' q' n : ℕ) (hn : p' + q' = n) (r : ℚ) :
    readTotal p q n
      (((mapBicomplex rationalCoefficients diskBicomplex).ιTotal
        (ComplexShape.down ℕ) p' q' n hn).hom (rationalUnit r)) =
      if p' = p ∧ q' = q then r else 0 := by
  have h : (mapBicomplex rationalCoefficients diskBicomplex).ιTotal
      (ComplexShape.down ℕ) p' q' n hn ≫
        totalCoefficientComparisonX rationalCoefficients (ComplexShape.down ℕ)
          diskBicomplex n ≫ rationalCoefficients.map (totalCoordinate p q n) =
      rationalCoefficients.map (if p' = p ∧ q' = q then 𝟙 ZModule else 0) := by
    rw [← Category.assoc, ιTotal_totalCoefficientComparisonX,
      ← rationalCoefficients.map_comp, ιTotal_totalCoordinate]
  have hv := congrArg (fun f : rationalCoefficients.obj ZModule ⟶
      rationalCoefficients.obj ZModule => evaluateRational (f.hom (rationalUnit r))) h
  by_cases hc : p' = p ∧ q' = q
  · simpa [readTotal, hc] using hv
  · simpa [readTotal, hc, evaluateRational] using hv

example : readTotal 1 0 1
    ((((mapBicomplex rationalCoefficients diskBicomplex).partialTotalι 1).f 1).hom
      (mappedPartialCell 1 ⟨1, by omega⟩ 0 1 rfl 2)) = 2 := by
  have h := (mapBicomplex rationalCoefficients diskBicomplex).
    partialTotalComponent_comp_partialTotalι 1 (⟨1, by omega⟩ : Fin 2) 0 1 rfl
  have hv := congrArg (fun f => f.hom (rationalUnit 2)) h
  simp only [ModuleCat.comp_apply] at hv
  rw [hv, readTotal_cell]
  norm_num

/-- Bottom and a negative cut are tested on their actual zero comparison maps. -/
example : partialTotalEIntCoefficientComparison rationalCoefficients diskBicomplex ⊥ = 0 :=
  partialTotalEIntCoefficientComparison_bot _ _

example : partialTotalEIntCoefficientComparison rationalCoefficients diskBicomplex
    ((-1 : ℤ) : EInt) = 0 := by
  exact partialTotalEIntCoefficientComparison_coe_of_neg _ _ (-1) (by omega)

end PartialTotalCoefficientValues
