/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import MathlibExt.RingTheory.TrivSqZeroExt.FiniteBaseChange

/-!
# Finite square-zero scalar extension examples

These examples distinguish the constant and infinitesimal coordinates over `ℤ`, test the
non-flat scalar extension `ℤ → ZMod 2`, and exercise axis, diagonal and weighted maps.
-/

open scoped BigOperators TensorProduct

noncomputable section

namespace FiniteBaseChangeTest

open TrivSqZeroExt

private abbrev W (A : Type) := TrivSqZeroExt A (Fin 2 → A)

private def z : W ℤ := (3, fun i ↦ if i = 0 then 5 else 7)

example : finiteBasis ℤ (Fin 2) none = (1 : W ℤ) := finiteBasis_none

example : finiteBasis ℤ (Fin 2) (some 0) = (inr (Pi.single 0 1) : W ℤ) := finiteBasis_some 0

example : (finiteBaseChange ℤ ℤ (Fin 2) ((2 : ℤ) ⊗ₜ[ℤ] z)).snd 1 = 14 := by
  rw [finiteBaseChange_tmul]
  change (2 : ℤ) * algebraMap ℤ ℤ 7 = 14
  norm_num

example : (finiteBaseChange ℤ ℤ (Fin 2)).symm (2 ⊗ₜ[ℤ] z |> finiteBaseChange ℤ ℤ (Fin 2)) =
    (2 : ℤ) ⊗ₜ[ℤ] z := (finiteBaseChange ℤ ℤ (Fin 2)).symm_apply_apply _

example (f : ℤ →ₐ[ℤ] ZMod 2) (t : ℤ ⊗[ℤ] W ℤ) :
    finiteBaseChange ℤ (ZMod 2) (Fin 2) (Algebra.TensorProduct.map f (AlgHom.id ℤ _) t) =
      mapCoefficients f.toRingHom (Fin 2) (finiteBaseChange ℤ ℤ (Fin 2) t) :=
  finiteBaseChange_natural ℤ ℤ (Fin 2) f t

example (t : ZMod 2 ⊗[ℤ] W ℤ) :
    (finiteBaseChange ℤ (ZMod 2) (Fin 2) t).fst =
      (fstHom ℤ ℤ (Fin 2 → ℤ)).baseChangeAugmentation (ZMod 2) t :=
  fst_finiteBaseChange ℤ (ZMod 2) (Fin 2) t

example : RingHom.ker ((fstHom ℤ ℤ (Fin 2 → ℤ)).baseChangeAugmentation
    (ZMod 2)).toRingHom ^ 2 = ⊥ :=
  AlgHom.ker_baseChangeAugmentation_pow_eq_bot _ _ (finiteBasis ℤ (Fin 2)) none
    (fun z ↦ (finiteBasis_repr_none z).symm) 2 (kerIdeal_sq ℤ (Fin 2 → ℤ))

/-- Projection to the second axis picks the coefficient `7`, not the constant `3` or first
coefficient `5`. -/
example :
    (TrivSqZeroExt.map
      (Matrix.of (fun (_ : Unit) (i : Fin 2) ↦ if i = 1 then (1 : ℤ) else 0)).mulVecLin z).snd () =
      7 := by
  rw [snd_map, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  norm_num [Fin.sum_univ_two, z]

/-- Pullback by the all-ones row sums the two axis coefficients. -/
example :
    (TrivSqZeroExt.map (Matrix.of (fun (_ : Unit) (_ : Fin 2) ↦ (1 : ℤ))).mulVecLin z).snd () =
      12 := by
  rw [snd_map, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  norm_num [Fin.sum_univ_two, z]

private def weights : Matrix (Fin 1) (Fin 2) ℤ :=
  Matrix.of fun _ i ↦ if i = 0 then 2 else 3

/-- A row with weights `(2,3)` applied to `(5,7)` becomes the nonzero row value `1` after
reduction mod `2`. -/
example :
    (finiteBaseChange ℤ (ZMod 2) (Fin 1)
      (Algebra.TensorProduct.map (AlgHom.id ℤ (ZMod 2))
        (TrivSqZeroExt.map weights.mulVecLin) (1 ⊗ₜ[ℤ] z))).snd 0 = 1 := by
  rw [finiteBaseChange_map_matrix, snd_map, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, finiteBaseChange_tmul]
  change (∑ i : Fin 2, algebraMap ℤ (ZMod 2) (weights 0 i) *
    (1 * algebraMap ℤ (ZMod 2) (if i = 0 then 5 else 7))) = 1
  rw [Fin.sum_univ_two]
  decide

example : DualNumber.baseChange ℤ (ZMod 2) (1 ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) =
    (DualNumber.eps : DualNumber (ZMod 2)) := DualNumber.baseChange_eps ℤ (ZMod 2)

example : (DualNumber.baseChange ℤ (ZMod 2)).symm (DualNumber.eps : DualNumber (ZMod 2)) =
    1 ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ) := by
  apply (DualNumber.baseChange ℤ (ZMod 2)).injective
  rw [AlgEquiv.apply_symm_apply, DualNumber.baseChange_eps]

end FiniteBaseChangeTest
