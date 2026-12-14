/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionFiniteClass
import Mathlib.Data.Rat.Defs
private import Mathlib.Tactic

/-!
# Nonzero rational 2×2 native-page naturality

Every cell of the actual grid is `ℚ²`, and both axes have the nonzero
differential `(x,y) ↦ (x,0)`. The native kernel and cokernel leave the second
coordinate, so all four first- and second-page classes are nonzero.

The actual bicomplex map `(x,y) ↦ (0,3y)` is neither monic nor epic, but
reads as three on those classes. The unnormalized `(1,1)` first-page reader
has the original negative sign. The actual fourth-page map is read through
the original total-cycle/image/cokernel class, including scalar composition
`2 → 3 → 6`, zero and nonidentity controls.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂ ModuleCat.SplitProjection

namespace SplitProjectionBicomplexNaturalityTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev K := grid Q Q
private abbrev S := K.partialTotalSpectralObject.spectralSequence
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

private def scale (t : ℚ) : Q ⟶ Q := ModuleCat.ofHom (t • LinearMap.id)
private def coefficient (t : ℚ) : K ⟶ K := gridMap (0 : Q ⟶ Q) (scale t)
private def firstProjection : K ⟶ K := gridMap (𝟙 Q) (0 : Q ⟶ Q)
private abbrev firstClass (p q : Fin 2) := firstPageClass Q Q p q
private abbrev secondClass (p q : Fin 2) := secondPageClass Q Q p q
private abbrev firstReader (p q : Fin 2) := (gridFirstPageIso Q Q p q).hom
private abbrev secondReader (p q : Fin 2) := (gridSecondPageIso Q Q p q).hom
private abbrev sequenceMap (t : ℚ) := partialTotalSpectralSequenceMap (coefficient t)
private abbrev pageMap (t : ℚ) (r : ℤ) (hr : 1 ≤ r) := (sequenceMap t).hom r hr

private theorem id_Q_ne_zero : (𝟙 Q) ≠ 0 := by
  intro h
  have h₁ := congrArg (fun f : Q ⟶ Q ↦ f.hom 1) h
  norm_num at h₁

private theorem scale_comp (t s : ℚ) : scale t ≫ scale s = scale (t * s) := by
  ext x
  change s * (t * x) = (t * s) * x
  ring

private theorem coefficient_comp (t s : ℚ) :
    coefficient t ≫ coefficient s = coefficient (t * s) := by
  simp only [coefficient, gridMap_comp, zero_comp, scale_comp]

private theorem firstProjection_ne_zero : firstProjection ≠ 0 := by
  intro h
  have h₁ := congrArg (fun f : K ⟶ K ↦ ((f.f 0).f 0).hom (1, 0)) h
  norm_num [firstProjection, gridMap, gridMapComponent, columnMap,
    columnMapComponent, productMap] at h₁

private theorem firstProjection_coefficient_three : firstProjection ≫ coefficient 3 = 0 := by
  simp only [firstProjection, coefficient, gridMap_comp, comp_zero, zero_comp, gridMap_zero]

private theorem coefficient_three_firstProjection : coefficient 3 ≫ firstProjection = 0 := by
  simp only [firstProjection, coefficient, gridMap_comp, comp_zero, zero_comp, gridMap_zero]

private theorem coefficient_three_not_mono : ¬ Mono (coefficient 3) := by
  intro h
  letI := h
  have h₀ : firstProjection = 0 := (cancel_mono (coefficient 3)).1
    (by simp only [firstProjection_coefficient_three, zero_comp])
  exact firstProjection_ne_zero h₀

private theorem coefficient_three_not_epi : ¬ Epi (coefficient 3) := by
  intro h
  letI := h
  have h₀ : firstProjection = 0 := (cancel_epi (coefficient 3)).1
    (by simp only [coefficient_three_firstProjection, comp_zero])
  exact firstProjection_ne_zero h₀

private theorem firstClass_ne_zero (p q : Fin 2) : firstClass p q ≠ 0 := by
  intro h
  have h₁ := firstPageClass_read Q Q p q
  rw [h, zero_comp] at h₁
  exact id_Q_ne_zero h₁.symm

private theorem secondClass_ne_zero (p q : Fin 2) : secondClass p q ≠ 0 := by
  intro h
  have h₁ := secondPageClass_read Q Q p q
  rw [h, zero_comp] at h₁
  exact id_Q_ne_zero h₁.symm

private theorem first_map_read (t : ℚ) (p q : Fin 2) :
    firstClass p q ≫ (pageMap t 1 (by omega)).f (p.val, q.val) ≫ firstReader p q = scale t := by
  simpa only [Category.assoc, firstPageClass_read, Category.comp_id] using
    firstPageClass_naturality (0 : Q ⟶ Q) (scale t) p q =≫ firstReader p q

private theorem second_map_read (t : ℚ) (p q : Fin 2) :
    secondClass p q ≫ (pageMap t 2 (by omega)).f (p.val, q.val) ≫ secondReader p q = scale t := by
  simpa only [Category.assoc, secondPageClass_read, Category.comp_id] using
    secondPageClass_naturality (0 : Q ⟶ Q) (scale t) p q =≫ secondReader p q

private theorem pageMap_comp (t s : ℚ) (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) :
    (pageMap t r hr).f (p, q) ≫ (pageMap s r hr).f (p, q) =
      (pageMap (t * s) r hr).f (p, q) := by
  have h := partialTotalSpectralSequenceFunctor.map_comp (coefficient t) (coefficient s)
  rw [coefficient_comp] at h
  have h₁ := congrArg (fun f : S ⟶ S ↦ (f.hom r hr).f (p, q)) h
  simpa only [partialTotalSpectralSequenceFunctor, CategoryTheory.SpectralSequence.comp_hom,
    HomologicalComplex.comp_f] using h₁.symm

private def rawFirstOneOneReader : (S.page 1).X (1, 1) ⟶ Q :=
  (K.partialTotalSpectralSequenceFirstPageRowIso 1 1).hom ≫
    (K.totalRowHomologyIso 1 1).hom ≫ (columnHomologyOneIso Q Q).hom

private theorem rawFirstOneOneReader_eq_neg : rawFirstOneOneReader = -firstReader 1 1 := by
  have hPhase : ((((ComplexShape.down ℕ).ε 1) ^ 1)⁻¹ : ℤˣ) = -1 := by decide
  have h := K.partialTotalFirstPageVerticalHomologyIso_hom 1 1
  rw [hPhase] at h
  have h' : firstReader 1 1 = -rawFirstOneOneReader := by
    simpa [gridFirstPageIso, columnHomologyIso, rawFirstOneOneReader, Iso.trans_hom,
      Linear.units_smul_comp, Units.smul_def, Category.assoc] using
        h =≫ (columnHomologyOneIso Q Q).hom
  simpa only [neg_neg] using (congrArg (fun f ↦ -f) h').symm

private abbrev finiteClass := stableZeroClass Q Q 4 (by decide)
private abbrev finiteReader := stableZeroReader Q Q 4 (by decide)

private theorem finiteClass_ne_zero : finiteClass ≠ 0 := by
  intro h
  have h₁ := stableZeroClass_read Q Q 4 (by decide)
  rw [h, zero_comp] at h₁
  exact id_Q_ne_zero h₁.symm

private theorem finite_map_read (t : ℚ) :
    finiteClass ≫ (pageMap t 4 (by omega)).f (0, 0) ≫ finiteReader = scale t := by
  simpa only [Category.assoc, stableZeroClass_read, Category.comp_id] using
    stableZeroClass_naturality (0 : Q ⟶ Q) (scale t) 4 (by decide) =≫ finiteReader

private instance scale_three_isIso : IsIso (scale 3) := by
  refine ⟨⟨scale (1 / 3), ?_, ?_⟩⟩
  · norm_num [scale_comp, scale]
  · norm_num [scale_comp, scale]

private theorem second_map_three_isIso (p q : Fin 2) :
    IsIso ((pageMap 3 2 (by omega)).f (p.val, q.val)) := by
  have h : IsIso ((pageMap 3 2 (by omega)).f (p.val, q.val) ≫ secondReader p q) := by
    rw [gridSecondPageIso_hom_naturality]
    infer_instance
  letI := h
  exact IsIso.of_isIso_comp_right _ (secondReader p q)

example : (K.X 0).d 1 0 = projection Q Q := column_d_one_zero Q Q

example : (K.d 1 0).f 1 = projection Q Q := by
  simpa only [grid_d_one_zero] using (columnProjection_f_one (A := Q) (B := Q))

example : projection Q Q ≠ 0 := by
  intro h
  have h₁ := congrArg (fun f : product Q Q ⟶ product Q Q ↦ f.hom (1, 0)) h
  norm_num [projection] at h₁

example : IsZero ((K.X 2).X 0) := grid_term_bound Q Q 2 0 (by omega)

example : ¬ Mono (coefficient 3) := coefficient_three_not_mono

example : ¬ Epi (coefficient 3) := coefficient_three_not_epi

example : firstClass 0 0 ≠ 0 := firstClass_ne_zero 0 0

example : firstClass 0 1 ≠ 0 := firstClass_ne_zero 0 1

example : firstClass 1 0 ≠ 0 := firstClass_ne_zero 1 0

example : firstClass 1 1 ≠ 0 := firstClass_ne_zero 1 1

example : secondClass 0 0 ≠ 0 := secondClass_ne_zero 0 0

example : secondClass 0 1 ≠ 0 := secondClass_ne_zero 0 1

example : secondClass 1 0 ≠ 0 := secondClass_ne_zero 1 0

example : secondClass 1 1 ≠ 0 := secondClass_ne_zero 1 1

example : (firstClass 1 1 ≫ (pageMap 3 1 (by omega)).f (1, 1) ≫ firstReader 1 1).hom 1 = 3 := by
  norm_num [first_map_read, scale]

example : secondClass 0 0 ≫ (pageMap 3 2 (by omega)).f (0, 0) ≫ secondReader 0 0 = scale 3 :=
  second_map_read 3 0 0

example : secondClass 0 1 ≫ (pageMap 3 2 (by omega)).f (0, 1) ≫ secondReader 0 1 = scale 3 :=
  second_map_read 3 0 1

example : secondClass 1 0 ≫ (pageMap 3 2 (by omega)).f (1, 0) ≫ secondReader 1 0 = scale 3 :=
  second_map_read 3 1 0

example : (secondClass 1 1 ≫ (pageMap 3 2 (by omega)).f (1, 1) ≫ secondReader 1 1).hom 1 = 3 := by
  norm_num [second_map_read, scale]

example : firstClass 1 1 ≫ rawFirstOneOneReader = -𝟙 Q := by
  simp only [rawFirstOneOneReader_eq_neg, comp_neg, firstPageClass_read]

example :
    (firstClass 1 1 ≫ (pageMap 3 1 (by omega)).f (1, 1) ≫ rawFirstOneOneReader).hom 1 = -3 := by
  norm_num [rawFirstOneOneReader_eq_neg, comp_neg, first_map_read, scale]

example : firstClass 1 1 ≫ (pageMap 3 1 (by omega)).f (1, 1) ≫ rawFirstOneOneReader ≠ scale 3 := by
  intro h
  have h' : -scale 3 = scale 3 := by
    simpa only [rawFirstOneOneReader_eq_neg, comp_neg, first_map_read] using h
  have h₁ := congrArg (fun f : Q ⟶ Q ↦ f.hom 1) h'
  norm_num [scale] at h₁

example : secondClass 1 1 ≫ (pageMap 2 2 (by omega)).f (1, 1) ≫
    (pageMap 3 2 (by omega)).f (1, 1) ≫ secondReader 1 1 = scale 6 := by
  have h := pageMap_comp 2 3 2 (by omega) 1 1
  have h' : secondClass 1 1 ≫ (pageMap 2 2 (by omega)).f (1, 1) ≫
      (pageMap 3 2 (by omega)).f (1, 1) ≫ secondReader 1 1 =
    secondClass 1 1 ≫ (pageMap 6 2 (by omega)).f (1, 1) ≫ secondReader 1 1 := by
    simpa only [Category.assoc, show (2 : ℚ) * 3 = 6 by norm_num] using
      ((secondClass 1 1 ≫= h) =≫ secondReader 1 1)
  exact h'.trans (second_map_read 6 1 1)

example : IsIso ((pageMap 3 2 (by omega)).f (1, 1)) := second_map_three_isIso 1 1

example : (pageMap 3 2 (by omega)).f (1, 1) ≠ 𝟙 ((S.page 2).X (1, 1)) := by
  intro h
  have h₁ := second_map_read 3 1 1
  rw [h, Category.id_comp, secondPageClass_read] at h₁
  have h₂ := congrArg (fun f : Q ⟶ Q ↦ f.hom 1) h₁
  norm_num [scale] at h₂

example : finiteClass ≠ 0 := finiteClass_ne_zero

example : (finiteClass ≫ (pageMap 3 4 (by omega)).f (0, 0) ≫ finiteReader).hom 1 = 3 := by
  norm_num [finite_map_read, scale]

example : finiteClass ≫ (pageMap 2 4 (by omega)).f (0, 0) ≫
    (pageMap 3 4 (by omega)).f (0, 0) ≫ finiteReader = scale 6 := by
  have h := pageMap_comp 2 3 4 (by omega) 0 0
  have h' : finiteClass ≫ (pageMap 2 4 (by omega)).f (0, 0) ≫
      (pageMap 3 4 (by omega)).f (0, 0) ≫ finiteReader =
    finiteClass ≫ (pageMap 6 4 (by omega)).f (0, 0) ≫ finiteReader := by
    simpa only [Category.assoc, show (2 : ℚ) * 3 = 6 by norm_num] using
      ((finiteClass ≫= h) =≫ finiteReader)
  exact h'.trans (finite_map_read 6)

example : finiteClass ≫ (pageMap 0 4 (by omega)).f (0, 0) = 0 := by
  simpa only [scale, zero_smul, ModuleCat.ofHom_zero, zero_comp] using
    stableZeroClass_naturality (0 : Q ⟶ Q) (scale 0) 4 (by decide)

end SplitProjectionBicomplexNaturalityTests
