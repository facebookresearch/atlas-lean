/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.RelativeTensorBarWords
import Mathlib.Algebra.Module.Opposite
import Mathlib.LinearAlgebra.Matrix.Notation
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

/-!
# The interior relative-bar face on noncommuting integer matrices

The two matrix units r=E₀₁ and s=E₁₀ satisfy rs=E₀₀ and sr=E₁₁. A raw degree-two barPure
point uses unit right and left coefficients with the ordered word(r,s). The actual interior
face is decoded by matrix multiplication to rs, and its(0,0) entry is1. Reversing the word
reads0. The detector is an independent ground-linear map on degree-one bar terms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MulOpposite
open ModuleCat.RelativeTensorBar
open scoped TensorProduct Matrix

namespace MathlibExtTest.RelativeTensorBarNoncommuting

private abbrev R := Matrix (Fin 2) (Fin 2) ℤ
private abbrev M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ R
private abbrev N : ModuleCat.{0} R := ModuleCat.of R R
private abbrev Y := rightUnderlying ℤ R M
private abbrev X := leftUnderlying ℤ R N
private abbrev RK := ringUnderlying ℤ R

private def r : R := !![0, 1; 0, 0]
private def s : R := !![0, 0; 1, 0]

private lemma rs_value : (r * s) 0 0 = 1 := by
  simp [r, s, Matrix.mul_apply, Fin.sum_univ_two]

private lemma sr_value : (s * r) 0 0 = 0 := by
  simp [r, s, Matrix.mul_apply, Fin.sum_univ_two]

private lemma noncommuting : r * s ≠ s * r := by
  intro h
  have hv := congrArg (fun a : R => a 0 0) h
  rw [rs_value, sr_value] at hv
  norm_num at hv

/-- An independently defined bilinear product of the regular right and left coefficients. -/
private def coefficientProduct : Y ⊗ X ⟶ RK :=
  ModuleCat.MonoidalCategory.tensorLift (fun m n => m * n)
    (by intro m m' n; exact add_mul m m' n)
    (by
      intro c m n
      change (m * algebraMap ℤ R c) * n = c • (m * n)
      rw [Algebra.smul_def, ← Algebra.commutes c m, mul_assoc])
    (by intro m n n'; exact mul_add m n n')
    (by
      intro c m n
      change m * (algebraMap ℤ R c * n) = c • (m * n)
      rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes c m, mul_assoc])

private lemma coefficientProduct_tmul (m n : R) :
    coefficientProduct.hom ((show Y from m) ⊗ₜ[ℤ] (show X from n)) = m * n := rfl

private abbrev B := literalBar ℤ R M N

/-- Multiply all three degree-one factors, without using any face comparison inverse. -/
private def detector : B.obj (Opposite.op (SimplexCategory.mk 1)) ⟶ RK :=
  (α_ Y RK X).inv ≫ (rightAction ℤ R M ▷ X) ≫ coefficientProduct

private lemma detector_barPure (q : R) :
    detector.hom (barPure ℤ R M N 1 (1 : R) ![q] (1 : R)) = q := by
  simp only [barPure_val, powerPure_one]
  change coefficientProduct.hom
    ((rightAction ℤ R M ⊗ₘ 𝟙 X).hom
      ((α_ Y RK X).inv.hom
        ((show Y from (1 : R)) ⊗ₜ[ℤ]
          ((show RK from q) ⊗ₜ[ℤ] (show X from (1 : R)))))) = q
  rw [ModuleCat.MonoidalCategory.associator_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, rightAction_tmul, coefficientProduct_tmul]
  change ((1 : R) * q) * 1 = q
  simp

private def inputWord : B.obj (Opposite.op (SimplexCategory.mk 2)) :=
  barPure ℤ R M N 2 (1 : R) ![r, s] (1 : R)

private def outputWord : B.obj (Opposite.op (SimplexCategory.mk 1)) :=
  (B.map (SimplexCategory.δ (1 : Fin 3)).op).hom inputWord

private lemma outputWord_eq :
    outputWord = barPure ℤ R M N 1 (1 : R) ![r * s] (1 : R) := by
  dsimp only [outputWord, inputWord]
  rw [barPure_d_one]
  congr 1
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  rfl

example : r * s ≠ s * r := noncommuting

example : detector.hom outputWord = r * s := by
  rw [outputWord_eq, detector_barPure]

example : (detector.hom outputWord) 0 0 = 1 := by
  rw [outputWord_eq, detector_barPure, rs_value]

example : outputWord ≠ barPure ℤ R M N 1 (1 : R) ![s * r] (1 : R) := by
  intro h
  have hv := congrArg detector.hom h
  rw [outputWord_eq, detector_barPure, detector_barPure] at hv
  exact noncommuting hv

example : (detector.hom (barPure ℤ R M N 1 (1 : R) ![s * r] (1 : R))) 0 0 = 0 := by
  rw [detector_barPure, sr_value]

example : outputWord ≠ 0 := by
  intro h
  have hv : (detector.hom outputWord) 0 0 = 1 := by
    rw [outputWord_eq, detector_barPure, rs_value]
  rw [h, map_zero] at hv
  norm_num at hv

example : barPure ℤ R M N 0 (1 : R) (fun i => Fin.elim0 i) (1 : R) =
    (show Y from (1 : R)) ⊗ₜ[ℤ] (show X from (1 : R)) := by
  rw [barPure_val, powerPure_zero]

end MathlibExtTest.RelativeTensorBarNoncommuting
