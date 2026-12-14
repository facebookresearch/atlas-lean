/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalFiniteColumnComparison
public import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionClasses
public import Mathlib.Tactic.NormNum

/-!
# Original noninvertible split-projection maps with quasi-isomorphic finite totals

Use the existing rational split-projection grid and its actual coefficient map
`(0, 3)`. This map is neither monic nor epic on the bicomplex, but it is a
quasi-isomorphism on every finite partial total. Its original degree-zero column
class is created before any coordinate comparison and reads `3` after the map.
The grid, homology charts, and class constructors are imported without copying them.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂ ModuleCat.SplitProjection
open scoped ZeroObject

namespace MathlibExtTest.SplitProjectionFiniteColumnComparison

private abbrev Q : ModuleCat ℚ := ModuleCat.of ℚ ℚ
private abbrev K := grid Q Q

/-- The actual rational scalar-three automorphism and its scalar-one-third inverse. -/
private def tripleIso : Q ≅ Q where
  hom := (3 : ℚ) • 𝟙 Q
  inv := (1 / 3 : ℚ) • 𝟙 Q
  hom_inv_id := by
    ext x
    change (1 / 3 : ℚ) * (3 * x) = x
    rw [← mul_assoc]
    norm_num
  inv_hom_id := by
    ext x
    change (3 : ℚ) * ((1 / 3) * x) = x
    rw [← mul_assoc]
    norm_num

/-- The original two-coefficient grid map, killing the first coordinate. -/
private def coefficient : K ⟶ K := gridMap (0 : Q ⟶ Q) tripleIso.hom

/-- The original first-coordinate grid map annihilated on both sides by `coefficient`. -/
private def first : K ⟶ K := gridMap (𝟙 Q) (0 : Q ⟶ Q)

private theorem first_ne_zero : first ≠ 0 := by
  intro h
  have hv := congrArg (fun f : K ⟶ K ↦ ((f.f 0).f 0).hom ((1 : ℚ), (0 : ℚ))) h
  change ((1 : ℚ), (0 : ℚ)) = (0, 0) at hv
  exact one_ne_zero (congrArg Prod.fst hv)

private theorem first_coefficient : first ≫ coefficient = 0 := by
  simp only [first, coefficient, gridMap_comp, Category.id_comp, comp_zero, zero_comp,
    gridMap_zero]

private theorem coefficient_first : coefficient ≫ first = 0 := by
  simp only [first, coefficient, gridMap_comp, Category.comp_id, comp_zero, zero_comp,
    gridMap_zero]

private theorem column_coefficient_quasiIso : QuasiIso (columnMap (0 : Q ⟶ Q) tripleIso.hom) := by
  rw [HomologicalComplex.quasiIso_iff]
  intro q
  cases q with
  | zero =>
      rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
      haveI : IsIso (HomologicalComplex.homologyMap
          (columnMap (0 : Q ⟶ Q) tripleIso.hom) 0 ≫ (columnHomologyZeroIso Q Q).hom) := by
        rw [columnHomologyZeroIso_hom_naturality]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (columnHomologyZeroIso Q Q).hom
  | succ q =>
      cases q with
      | zero =>
          rw [HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap]
          haveI : IsIso (HomologicalComplex.homologyMap
              (columnMap (0 : Q ⟶ Q) tripleIso.hom) 1 ≫ (columnHomologyOneIso Q Q).hom) := by
            rw [columnHomologyOneIso_hom_naturality]
            infer_instance
          exact IsIso.of_isIso_comp_right _ (columnHomologyOneIso Q Q).hom
      | succ q =>
          have hK : (column Q Q).ExactAt (q + 2) :=
            HomologicalComplex.ExactAt.of_isZero
              (column_X_isZero_of_gt_one Q Q (q + 2)
                (Nat.succ_lt_succ (Nat.zero_lt_succ q)))
          exact (HomologicalComplex.quasiIsoAt_iff_exactAt
            (columnMap (0 : Q ⟶ Q) tripleIso.hom) (q + 2) hK).2 hK

private theorem coefficient_rows_quasiIso (p : ℕ) : QuasiIso (coefficient.f p) := by
  cases p with
  | zero => exact column_coefficient_quasiIso
  | succ p =>
      cases p with
      | zero => exact column_coefficient_quasiIso
      | succ p =>
          change QuasiIso (0 : (0 : ChainComplex (ModuleCat ℚ) ℕ) ⟶ 0)
          haveI : IsIso (0 : (0 : ChainComplex (ModuleCat ℚ) ℕ) ⟶ 0) :=
            ⟨⟨0, (isZero_zero (ChainComplex (ModuleCat ℚ) ℕ)).eq_of_src _ _,
              (isZero_zero (ChainComplex (ModuleCat ℚ) ℕ)).eq_of_src _ _⟩⟩
          infer_instance

/-- All finite partial-total maps are earned from the original row maps. -/
private theorem coefficient_partialTotal_quasiIso (N : ℕ) :
    QuasiIso (K.partialTotalHom coefficient N) :=
  quasiIso_partialTotalHom_of_rows coefficient N (fun p _ ↦ coefficient_rows_quasiIso p)

/-- The original column class reads the actual scalar three after coefficient transport. -/
private theorem original_column_class_read_three :
    columnClass Q Q 0 ≫ HomologicalComplex.homologyMap (coefficient.f 0) 0 ≫
        (columnHomologyIso Q Q 0).hom = tripleIso.hom := by
  change columnClass Q Q 0 ≫
      HomologicalComplex.homologyMap (columnMap (0 : Q ⟶ Q) tripleIso.hom) 0 ≫
        (columnHomologyIso Q Q 0).hom = tripleIso.hom
  rw [columnClass_naturality_assoc, columnClass_read, Category.comp_id]

example : ¬ Mono coefficient := by
  intro h
  letI := h
  exact first_ne_zero ((cancel_mono coefficient).1
    (by simp only [first_coefficient, zero_comp]))

example : ¬ Epi coefficient := by
  intro h
  letI := h
  exact first_ne_zero ((cancel_epi coefficient).1
    (by simp only [coefficient_first, comp_zero]))

example : QuasiIso (K.partialTotalHom coefficient 1) := coefficient_partialTotal_quasiIso 1

example : (columnClass Q Q 0 ≫ HomologicalComplex.homologyMap (coefficient.f 0) 0 ≫
    (columnHomologyIso Q Q 0).hom).hom 1 = (3 : ℚ) := by
  rw [original_column_class_read_three]
  change (3 : ℚ) * 1 = 3
  norm_num

example : columnClass Q Q 0 ≫ HomologicalComplex.homologyMap (coefficient.f 0) 0 ≠ 0 := by
  intro h
  have hv := original_column_class_read_three
  rw [h, zero_comp] at hv
  have hzero : tripleIso.hom = 0 := hv.symm
  have hvalue := congrArg (fun f : Q ⟶ Q ↦ f.hom 1) hzero
  change (3 : ℚ) * 1 = 0 at hvalue
  norm_num at hvalue

end MathlibExtTest.SplitProjectionFiniteColumnComparison
