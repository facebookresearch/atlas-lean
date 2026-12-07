/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.Diagonal
import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.CutProjection
import MathlibExt.Analysis.CStarAlgebra.Module.DirectSum.Grading
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Tactic.NormNum

/-!
Completed diagonals with identity and multiplication by `i`, finite coordinate cuts,
and the nontrivial swap grading of the actual coefficient self-module `ℂ × ℂ`.
All component bounds are proved from the original operator norm.
-/

namespace MathlibExtTest.GradingDiagonalConsumer

noncomputable section

open scoped CStarAlgebra CStarModule.Right RightActions
open CStarModule CStarModule.DirectSum

set_option autoImplicit false

private abbrev Coeff := ℂ × ℂ

local instance instCoeffOppositePartialOrder :
    PartialOrder Coeffᵐᵒᵖ := CStarAlgebra.spectralOrder Coeffᵐᵒᵖ
local instance instCoeffOppositeStarOrderedRing :
    StarOrderedRing Coeffᵐᵒᵖ := CStarAlgebra.spectralOrderedRing Coeffᵐᵒᵖ
private abbrev Fibres : Fin 2 → Type := fun _ => Coeff
private abbrev IntegerFibres : ℤ → Type := fun _ => Coeff

private def p : Coeff := (1, 0)
private def swapped : Coeff := (0, 1)

private def components (i : Fin 2) : AdjointableOperator.End Coeff Coeff :=
  if i = 0 then 1 else (Complex.I : ℂ) • 1

private theorem components_zero : components 0 = 1 := by simp [components]
private theorem components_one : components 1 = (Complex.I : ℂ) • 1 := by
  norm_num [components]

private theorem components_norm_le (i : Fin 2) : ‖components i‖ ≤ 1 := by
  by_cases hi : i = 0
  · rw [components, _root_.ite_eq_left hi]
    change ‖ContinuousLinearMap.id ℂ Coeff‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  · rw [components, _root_.ite_eq_right hi]
    change ‖(Complex.I : ℂ) • ContinuousLinearMap.id ℂ Coeff‖ ≤ 1
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ContinuousLinearMap.norm_id_le

private theorem components_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ‖components i‖ ≤ c :=
  ⟨1, zero_le_one, components_norm_le⟩

private def diagonal := completedDiagonal (B := Coeff) (E := Fibres) (F := Fibres)
  components components_bound

-- The components are genuinely unequal: their values on p have different imaginary parts.
example : components 0 ≠ components 1 := by
  intro h
  have hp := congrArg
    (fun T : AdjointableOperator.End Coeff Coeff => Complex.im (T p).1) h
  rw [components_zero, components_one] at hp
  have h01 : (0 : ℝ) = 1 := by
    simp [p, AdjointableOperator.smul_apply, AdjointableOperator.one_apply] at hp
  exact zero_ne_one h01

example :
    diagonal (completedSingle (B := Coeff) (E := Fibres) 0 p) =
      completedSingle (B := Coeff) (E := Fibres) 0 p := by
  change completedDiagonal components components_bound (completedSingle 0 p) = _
  rw [completedDiagonal_apply_completedSingle, components_zero, AdjointableOperator.one_apply]

example :
    diagonal (completedSingle (B := Coeff) (E := Fibres) 1 p) =
      completedSingle (B := Coeff) (E := Fibres) 1 ((Complex.I : ℂ) • p) := by
  change completedDiagonal components components_bound (completedSingle 1 p) = _
  rw [completedDiagonal_apply_completedSingle, components_one,
    AdjointableOperator.smul_apply, AdjointableOperator.one_apply]

-- The adjoint conjugates the nonreal second component.
example :
    diagonal.adjoint (completedSingle (B := Coeff) (E := Fibres) 1 p) =
      completedSingle (B := Coeff) (E := Fibres) 1 ((-Complex.I : ℂ) • p) := by
  change (completedDiagonal components components_bound).adjoint (completedSingle 1 p) = _
  rw [completedDiagonal_adjoint_apply_completedSingle, components_one,
    AdjointableOperator.smul_adjoint]
  have hid : (1 : AdjointableOperator.End Coeff Coeff).adjoint =
      ContinuousLinearMap.id ℂ Coeff := AdjointableOperator.id_adjoint
  rw [hid]
  simp

example : ‖diagonal‖ ≤ 1 :=
  completedDiagonal_norm_le components components_bound 1 zero_le_one components_norm_le

example (x : Coeff) :
    cutProjection (B := Coeff) (E := Fibres) ({0} : Set (Fin 2))
      (completedSingle 0 x) = completedSingle (B := Coeff) (E := Fibres) 0 x := by
  simpa using cutProjection_apply_completedSingle (B := Coeff) (E := Fibres)
    ({0} : Set (Fin 2)) 0 x

example (x : Coeff) :
    cutProjection (B := Coeff) (E := Fibres) ({0} : Set (Fin 2))
      (completedSingle 1 x) = 0 := by
  simpa using cutProjection_apply_completedSingle (B := Coeff) (E := Fibres)
    ({0} : Set (Fin 2)) 1 x

example : cutProjection (B := Coeff) (E := Fibres) (Set.univ : Set (Fin 2)) = 1 :=
  cutProjection_univ

example (x : Coeff) :
    cutInvolution (B := Coeff) (E := Fibres) ({0} : Set (Fin 2))
      (completedSingle 1 x) = -completedSingle (B := Coeff) (E := Fibres) 1 x := by
  simpa using cutInvolution_apply_completedSingle (B := Coeff) (E := Fibres)
    ({0} : Set (Fin 2)) 1 x

example :
    cutInvolution (B := Coeff) (E := Fibres) ({0} : Set (Fin 2)) *
      cutInvolution ({0} : Set (Fin 2)) = 1 :=
  cutInvolution_mul_self _

-- The integer cut includes zero and excludes a negative coordinate.
example (x : Coeff) :
    nonnegativeProjection (B := Coeff) (E := IntegerFibres) (completedSingle 0 x) =
      completedSingle (B := Coeff) (E := IntegerFibres) 0 x := by
  simpa using nonnegativeProjection_apply_completedSingle
    (B := Coeff) (E := IntegerFibres) 0 x

example (x : Coeff) :
    nonnegativeProjection (B := Coeff) (E := IntegerFibres) (completedSingle (-1) x) = 0 := by
  simpa using nonnegativeProjection_apply_completedSingle
    (B := Coeff) (E := IntegerFibres) (-1) x

private def coefficientGrading : CStarGrading Coeff := CStarGrading.swap ℂ
private def fibreGradings : ∀ i : Fin 2, CStarModuleGrading coefficientGrading (Fibres i) :=
  fun _ => CStarModuleGrading.self coefficientGrading

private theorem fibre_generator_p (i : Fin 2) : (fibreGradings i).generator p = swapped := by
  rw [fibreGradings, CStarModuleGrading.self_generator_apply]
  change (CStarGrading.swap ℂ).generatorAut p = swapped
  rw [CStarGrading.swap_generatorAut_apply]
  rfl

example :
    completedGenerator fibreGradings (completedSingle (B := Coeff) (E := Fibres) 0 p) =
      completedSingle (B := Coeff) (E := Fibres) 0 swapped := by
  rw [completedGenerator_single, fibre_generator_p]

-- The constructed completed grading has the same nontrivial generator value.
example :
    (grading fibreGradings).generator (completedSingle (B := Coeff) (E := Fibres) 0 p) =
      completedSingle (B := Coeff) (E := Fibres) 0 swapped := by
  rw [grading_generator_completedSingle, fibre_generator_p]

example :
    completedGenerator fibreGradings (completedSingle (B := Coeff) (E := Fibres) 0 p) ≠
      completedSingle (B := Coeff) (E := Fibres) 0 p := by
  rw [completedGenerator_single, fibre_generator_p]
  intro h
  have hp := (completedSingle (B := Coeff) (E := Fibres) 0).injective h
  have h01 : (0 : ℂ) = 1 := congrArg Prod.fst hp
  exact zero_ne_one h01

end

end MathlibExtTest.GradingDiagonalConsumer
