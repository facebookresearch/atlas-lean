/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.SymmetricBalancedCutsBoundary
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic

/-!
# Nonzero balanced heads and their signed cancellation

For k=A=ZMod 6 with lifted coefficients in Type 1, the two degree-(1,1)
balanced middle-head terms both read as two and are nonzero. Moving that head
across the balanced tensor gives their signed cancellation. Deconcatenation of
a two-letter word retains the same nonzero coefficient.
-/

noncomputable section
open scoped TensorProduct

namespace BalancedMiddleSignsTests

private abbrev R := ZMod 6
private abbrev U := ULift.{1} R
private abbrev T := TensorPower R 1 R
private abbrev B := (U ⊗[R] T) ⊗[R] (U ⊗[R] T)

private def word : T := PiTensorProduct.tprod R (fun _ : Fin 1 => (1 : R))
private def b (a : R) (m : U) : B := ((ULift.up a : U) ⊗ₜ[R] word) ⊗ₜ[R] (m ⊗ₜ[R] word)
private def tailRead : T →ₗ[R] R :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin 1) R)

private theorem tail_word : tailRead word = 1 := by
  unfold tailRead word
  rw [PiTensorProduct.lift.tprod]
  change (∏ i : Fin 1, (1 : R)) = 1
  simp

private def readTails : (T ⊗[R] T) →ₗ[R] R :=
  (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map tailRead tailRead)

private theorem read_tails : readTails (word ⊗ₜ[R] word) = 1 := by
  unfold readTails
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, tail_word]
  change (TensorProduct.lid R R) ((1 : R) ⊗ₜ[R] (1 : R)) = 1
  rw [TensorProduct.lid_tmul]
  exact one_smul _ _

private def readB : B →ₗ[R] R :=
  ((TensorProduct.lid R R).toLinearMap.comp
    (TensorProduct.map (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap readTails)).comp
      (ModuleCat.Algebra.Hochschild.Symmetric.balancedCoefficientShuffleEquiv
        R R U 1 1).toLinearMap

private theorem read_b (a : R) (m : U) : readB (b a m) = a * m.down := by
  have he := ModuleCat.Algebra.Hochschild.Symmetric.balancedCoefficientShuffleEquiv_tmul
    R R U 1 1 (ULift.up a : U) m word word
  have h := congrArg (fun z : U ⊗[R] (T ⊗[R] T) =>
    (TensorProduct.lid R R)
      (TensorProduct.map (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap readTails z)) he
  change readB (b a m) =
    (TensorProduct.lid R R)
      (TensorProduct.map (ULift.moduleEquiv : U ≃ₗ[R] R).toLinearMap readTails
        ((a • m) ⊗ₜ[R] (word ⊗ₜ[R] word))) at h
  rw [TensorProduct.map_tmul, read_tails] at h
  change readB (b a m) = (TensorProduct.lid R R) ((a * m.down) ⊗ₜ[R] (1 : R)) at h
  rw [TensorProduct.lid_tmul] at h
  exact h.trans (mul_one _)

example : b (2 : R) (ULift.up 1 : U) ≠ 0 ∧
    b 1 ((2 : R) • (ULift.up 1 : U)) ≠ 0 ∧
      b (2 : R) (ULift.up 1 : U) - b 1 ((2 : R) • (ULift.up 1 : U)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have e := congrArg readB h
    rw [read_b, map_zero] at e
    exact (by decide : ¬(2 : ZMod 6) * 1 = 0) e
  · intro h
    have e := congrArg readB h
    rw [read_b, map_zero] at e
    change (1 : ZMod 6) * (2 * 1) = 0 at e
    exact (by decide : ¬(1 : ZMod 6) * (2 * 1) = 0) e
  · unfold b
    have h := ModuleCat.Algebra.Hochschild.Symmetric.algebraMiddleHead_signed_cancel
      R R U 1 1 (2 : R) (ULift.up 1 : U) word word
    simpa only [show (-1 : ℤ) ^ (1 + 1) = 1 by decide,
      show (-1 : ℤ) ^ 1 = -1 by decide, one_zsmul, neg_one_zsmul,
      one_smul, neg_one_smul, TensorProduct.neg_tmul, sub_eq_add_neg] using h

example : readB (ModuleCat.Algebra.Hochschild.Symmetric.algebraDeconcatCut R R U 1 1
    ((ULift.up 2 : U) ⊗ₜ[R] PiTensorProduct.tprod R
      (Fin.append (fun _ : Fin 1 => (1 : R)) (fun _ : Fin 1 => (1 : R))))) = 2 := by
  rw [ModuleCat.Algebra.Hochschild.Symmetric.algebraDeconcatCut_tprod]
  change readB (b 1 (ULift.up 2 : U)) = 2
  rw [read_b]
  exact one_mul _

end BalancedMiddleSignsTests
