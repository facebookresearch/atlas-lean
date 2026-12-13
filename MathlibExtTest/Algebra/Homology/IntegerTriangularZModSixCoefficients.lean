/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.IntegerTriangularCoefficientNaturality
public import MathlibExtTest.Algebra.Homology.CountableTriangularZModSix
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.NormNum

/-!
# Original integer coordinates under a noninvertible coefficient map

The original full integer family is zero below -2 and is ℤ/6 at every later
index. Its earned Nat-coordinate chart identifies its positive triangular
map with the original countable ℤ/6 example.

The actual inverse has readouts 1, 5, 3 at original indices -2, -1, 0.
The full integer coefficient-two map commutes with that inverse and changes
the same readouts to 2, 4, 0. The original lower row -3 remains zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.IntegerTriangularZModSixCoefficients

open CountableTriangularZModSix

local notation "C" => ModuleCat.{0} ℤ

/-- The original negative lower bound. -/
abbrev bound : ℤ := -2

/-- The original integer family has actual zero objects below its lower bound. -/
def integerFamily (i : ℤ) : C := if bound ≤ i then coefficient else 0

/-- The lower rows satisfy the genuine zero-object condition. -/
theorem integerFamily_zero_below (i : ℤ) (hi : i < bound) : IsZero (integerFamily i) := by
  simp only [integerFamily, if_neg (not_le.mpr hi)]
  exact isZero_zero C

local instance originalPositiveProduct : HasProduct (Pi.positiveFamily bound integerFamily) :=
  HasLimit.mk ⟨Pi.positiveProductFan bound integerFamily,
    Pi.positiveProductFanIsLimit bound integerFamily integerFamily_zero_below⟩

/-- Each original positive row has its actual coefficient-module coordinate. -/
def positiveChart (n : ℕ) : integerFamily (bound + (n : ℤ)) ≅ coefficient :=
  eqToIso (by simp only [integerFamily, if_pos (show bound ≤ bound + (n : ℤ) by omega)])

/-- The actual Nat-index comparison is earned from the full original product. -/
def originalIndex : (∏ᶜ integerFamily) ≅ ∏ᶜ Pi.positiveFamily bound integerFamily :=
  Pi.indexNatIso bound integerFamily integerFamily_zero_below

/-- Native product universality assembles the actual positive coefficient charts. -/
def positiveProductChart : (∏ᶜ Pi.positiveFamily bound integerFamily) ≅ P :=
  Pi.mapIso positiveChart

/-- The full original integer product has the earned coefficient chart. -/
def originalChart : (∏ᶜ integerFamily) ≅ P := originalIndex ≪≫ positiveProductChart

/-- The original diagonal is the identity at each actual positive integer row. -/
def integerDiagonal (n : ℕ) : integerFamily (bound + (n : ℤ)) ≅
    integerFamily (bound + (n : ℤ)) := Iso.refl _

/-- The original earlier-row data use the same ℤ/6 correction through actual row charts. -/
def integerEntry (n : ℕ) (k : Fin n) : integerFamily (bound + (k.val : ℤ)) ⟶
    integerFamily (bound + (n : ℤ)) :=
  (positiveChart k.val).hom ≫ lowerEntry n k ≫ (positiveChart n).inv

/-- The original full integer triangular isomorphism. -/
def originalIso : (∏ᶜ integerFamily) ≅ ∏ᶜ integerFamily :=
  Pi.integerLowerTriangularIso bound integerFamily integerFamily
    integerFamily_zero_below integerFamily_zero_below integerDiagonal integerEntry

private theorem positiveChart_diagonal (n : ℕ) :
    (positiveChart n).hom ≫ (diagonal n).hom =
      (integerDiagonal n).hom ≫ (positiveChart n).hom := by
  simp only [diagonal, integerDiagonal, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem positiveChart_entry (n : ℕ) (k : Fin n) :
    (positiveChart k.val).hom ≫ lowerEntry n k =
      integerEntry n k ≫ (positiveChart n).hom := by
  simp only [integerEntry, Category.assoc, Iso.inv_hom_id_assoc]

private theorem positiveProductChart_hom :
    positiveProductChart.hom = Pi.map (fun n => (positiveChart n).hom) := by
  apply Pi.hom_ext
  intro n
  simp only [positiveProductChart, Pi.mapIso_hom_π, Pi.map_π]

/-- The original full integer coordinate preserves every actual positive integer projection. -/
@[reassoc]
theorem originalChart_π (n : ℕ) : originalChart.hom ≫ Pi.π family n =
    Pi.π integerFamily (bound + (n : ℤ)) ≫ (positiveChart n).hom := by
  simp only [originalChart, originalIndex, positiveProductChart, Iso.trans_hom, Category.assoc,
    Pi.mapIso_hom_π, Pi.indexNatIso_hom_π_assoc]

/-- The original inverse is the SAME existing countable inverse in its earned coordinate chart. -/
theorem originalIso_inverse_chart : originalIso.inv ≫ originalChart.hom =
    originalChart.hom ≫ triangularIso.inv := by
  have ht := Pi.lowerTriangularInverseMap_naturality
    (Pi.positiveFamily bound integerFamily) (Pi.positiveFamily bound integerFamily) family family
    integerDiagonal integerEntry diagonal lowerEntry
    (fun n => (positiveChart n).hom) (fun n => (positiveChart n).hom)
    (by exact positiveChart_diagonal) (by exact positiveChart_entry)
  have hp : positiveProductChart.hom ≫ triangularIso.inv =
      (Pi.lowerTriangularIso (Pi.positiveFamily bound integerFamily)
        (Pi.positiveFamily bound integerFamily) integerDiagonal integerEntry).inv ≫
        positiveProductChart.hom := by
    simpa only [positiveProductChart_hom, triangularIso] using ht
  simpa only [originalIso, originalChart, originalIndex, Pi.integerLowerTriangularIso,
    Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun f => originalIndex.hom ≫ f) hp.symm

/-- The original full integer input is formed before the triangular inverse. -/
def originalOnes : integers ⟶ ∏ᶜ integerFamily := allOnes ≫ originalChart.inv

/-- The earned original coordinate maps the original input back to the countable input. -/
theorem originalOnes_chart : originalOnes ≫ originalChart.hom = allOnes := by
  simp only [originalOnes, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual original inverse input. -/
def originalInverseInput : ∏ᶜ integerFamily := originalIso.inv (originalOnes (1 : ℤ))

/-- The original positive-row reader keeps the actual index bound+n. -/
def originalReader (n : ℕ) : (∏ᶜ integerFamily) ⟶ coefficient :=
  Pi.π integerFamily (bound + (n : ℤ)) ≫ (positiveChart n).hom

private theorem originalOnes_inverse_chart :
    originalOnes ≫ originalIso.inv ≫ originalChart.hom = allOnes ≫ triangularIso.inv := by
  rw [originalIso_inverse_chart, ← Category.assoc, originalOnes_chart]

/-- Each actual original integer inverse readout is the same original countable readout. -/
theorem originalReader_inverse (n : ℕ) :
    originalReader n originalInverseInput = Pi.π family n inverseInput := by
  have hp := congrArg (fun f : integers ⟶ P => f ≫ Pi.π family n) originalOnes_inverse_chart
  have hr : originalOnes ≫ originalIso.inv ≫ originalReader n =
      allOnes ≫ triangularIso.inv ≫ Pi.π family n := by
    simpa only [Category.assoc, originalChart_π, originalReader] using hp
  exact congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hr

/-- The actual inverse at original integer indices -2, -1, 0 reads 1, 5, 3. -/
theorem originalInverse_coordinates :
    originalReader 0 originalInverseInput = 1 ∧ originalReader 1 originalInverseInput = 5 ∧
      originalReader 2 originalInverseInput = 3 := by
  rcases inverseInput_first_three with ⟨h0, h1, h2⟩
  exact ⟨(originalReader_inverse 0).trans h0, (originalReader_inverse 1).trans h1,
    (originalReader_inverse 2).trans h2⟩

/-- The actual full integer coefficient-two family includes the original lower zero rows. -/
def twice (i : ℤ) : integerFamily i ⟶ integerFamily i := (2 : ℕ) • 𝟙 _

/-- Native product lift of the actual integer coefficient family. -/
def coefficientTwo : (∏ᶜ integerFamily) ⟶ ∏ᶜ integerFamily := Pi.map twice

private theorem twice_diagonal (n : ℕ) : twice (bound + (n : ℤ)) ≫ (integerDiagonal n).hom =
    (integerDiagonal n).hom ≫ twice (bound + (n : ℤ)) := by
  simp only [twice, integerDiagonal, Iso.refl_hom, Category.comp_id, Category.id_comp]

private theorem twice_entry (n : ℕ) (k : Fin n) :
    twice (bound + (k.val : ℤ)) ≫ integerEntry n k =
      integerEntry n k ≫ twice (bound + (n : ℤ)) := by
  simp only [twice, Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id]

/-- The new original-integer coefficient law gives the actual inverse square. -/
theorem coefficientTwo_inverse_commute : coefficientTwo ≫ originalIso.inv =
    originalIso.inv ≫ coefficientTwo := by
  exact Pi.integerLowerTriangularIso_inv_naturality bound integerFamily integerFamily
    integerFamily integerFamily integerFamily_zero_below integerFamily_zero_below
    integerFamily_zero_below integerFamily_zero_below integerDiagonal integerEntry
    integerDiagonal integerEntry twice twice (by exact twice_diagonal) (by exact twice_entry)

/-- The doubled original input is supplied before applying the actual integer inverse. -/
def doubledOriginalInverse : ∏ᶜ integerFamily :=
  originalIso.inv (coefficientTwo (originalOnes (1 : ℤ)))

/-- The actual coefficient square identifies the doubled original inverse input. -/
theorem doubledOriginalInverse_eq :
    doubledOriginalInverse = coefficientTwo originalInverseInput :=
  congrArg (fun f => f (originalOnes (1 : ℤ))) coefficientTwo_inverse_commute

private theorem coefficientTwo_reader (n : ℕ) : coefficientTwo ≫ originalReader n =
    (2 : ℕ) • originalReader n := by
  change Pi.map twice ≫ (Pi.π integerFamily (bound + (n : ℤ)) ≫ (positiveChart n).hom) = _
  rw [← Category.assoc, Pi.map_π]
  simp only [twice, originalReader, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id]

/-- The original doubled inverse readout is twice the same original readout. -/
theorem doubledOriginalInverse_reader (n : ℕ) :
    originalReader n doubledOriginalInverse = (2 : ℕ) • originalReader n originalInverseInput := by
  rw [doubledOriginalInverse_eq]
  exact congrArg (fun f => f originalInverseInput) (coefficientTwo_reader n)

/-- At the same original integer indices, the doubled inverse reads 2, 4, 0. -/
theorem doubledOriginalInverse_coordinates : originalReader 0 doubledOriginalInverse = 2 ∧
    originalReader 1 doubledOriginalInverse = 4 ∧ originalReader 2 doubledOriginalInverse = 0 := by
  rcases originalInverse_coordinates with ⟨h0, h1, h2⟩
  constructor
  · rw [doubledOriginalInverse_reader, h0]
    norm_num [nsmul_eq_mul]
  · constructor
    · rw [doubledOriginalInverse_reader, h1]
      norm_num [nsmul_eq_mul]
    · rw [doubledOriginalInverse_reader, h2]
      norm_num [nsmul_eq_mul]

/-- The actual original inverse retains its lower zero row at integer -3. -/
theorem originalInverse_below : Pi.π integerFamily (-3) originalInverseInput = 0 := by
  have hp := Pi.integerLowerTriangularIso_inv_π_below bound integerFamily integerFamily
    integerFamily_zero_below integerFamily_zero_below integerDiagonal integerEntry
    (-3) (by decide : (-3 : ℤ) < bound)
  exact congrArg (fun f => f (originalOnes (1 : ℤ))) hp

/-- The full original coefficient family is actual scalar two on its product. -/
theorem coefficientTwo_eq_scalar : coefficientTwo = (2 : ℕ) • 𝟙 (∏ᶜ integerFamily) := by
  apply Pi.hom_ext
  intro i
  rw [coefficientTwo, Pi.map_π]
  simp only [twice, Preadditive.comp_nsmul, Preadditive.nsmul_comp,
    Category.comp_id, Category.id_comp]

/-- The original integer all-ones input retains its six-torsion relation. -/
theorem originalOnes_six_smul : (6 : ℕ) • originalOnes = 0 := by
  have h6 : (6 : ℕ) • allOnes = 0 := by
    apply Pi.hom_ext
    intro n
    rw [Preadditive.nsmul_comp, allOnes_π, zero_comp]
    exact unitCoefficient_six_smul
  rw [originalOnes, ← Preadditive.nsmul_comp, h6, zero_comp]

/-- A nonzero original full-integer input killed by coefficient two. -/
def killedOriginalInput : integers ⟶ ∏ᶜ integerFamily := (3 : ℕ) • originalOnes

/-- The original input is nonzero, detected through the actual integer coordinate chart. -/
theorem killedOriginalInput_ne_zero : killedOriginalInput ≠ 0 := by
  intro hz
  have hp := congrArg (fun f => f ≫ originalChart.hom) hz
  simp only [killedOriginalInput, Preadditive.nsmul_comp, originalOnes_chart, zero_comp] at hp
  have hr := congrArg (fun f : integers ⟶ P => f ≫ Pi.π family 0) hp
  simp only [Preadditive.nsmul_comp, allOnes_π, zero_comp] at hr
  have he := congrArg (fun f : integers ⟶ coefficient => f (1 : ℤ)) hr
  change (3 : ℕ) • unitCoefficient (1 : ℤ) = (0 : ZMod 6) at he
  rw [unitCoefficient_apply] at he
  norm_num [nsmul_eq_mul] at he

/-- The actual nonzero original input is killed by the same full-integer coefficient map. -/
theorem killedOriginalInput_coefficientTwo_zero : killedOriginalInput ≫ coefficientTwo = 0 := by
  rw [coefficientTwo_eq_scalar, Preadditive.comp_nsmul, Category.comp_id,
    killedOriginalInput, smul_smul]
  exact originalOnes_six_smul

/-- The original full-integer coefficient map is not monic. -/
theorem coefficientTwo_not_mono : ¬ Mono coefficientTwo := by
  intro hm
  letI := hm
  exact killedOriginalInput_ne_zero ((cancel_mono coefficientTwo).mp
    (by simpa only [zero_comp] using killedOriginalInput_coefficientTwo_zero))

/-- The full-integer coefficient map commutes with the original inverse while remaining nonIso. -/
theorem coefficientTwo_not_isIso : ¬ IsIso coefficientTwo := by
  intro hi
  letI := hi
  exact coefficientTwo_not_mono inferInstance

end MathlibExtTest.IntegerTriangularZModSixCoefficients
