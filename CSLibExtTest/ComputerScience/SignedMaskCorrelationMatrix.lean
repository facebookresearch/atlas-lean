/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.ComputerScience.SignedMaskCorrelationMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for signed mask-correlation matrices

The tests apply `Cslib.Crypto.SymmetricKey.MaskCorrelation.signedMaskCorrelationMatrix_spec`
to a two-input-bit, one-output-bit projection and its complement. They check the Fourier
coefficient, correlation, agreement probability, and bias at positive, negative, and zero
signed entries, including either zero mask and both zero masks.
-/

@[expose] public section

namespace CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrix

open Cslib.Crypto.SymmetricKey.PilingUp Cslib.Crypto.SymmetricKey.MaskCorrelation

private noncomputable def statistics (S : (Fin 2 → Bool) → (Fin 1 → Bool))
    (u : Fin 2 → Bool) (v : Fin 1 → Bool) : ℝ × ℝ × ℝ × ℝ :=
  let μ := (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).map
    (fun x => parity u x ^^ parity v (S x))
  (StatMech.Probability.khc_fourierCoeff (fun x => bitSign (parity v (S x)))
    (Finset.univ.filter fun i => u i), correlation μ, (μ false).toReal, bias μ)

private theorem statistics_of_entry (S : (Fin 2 → Bool) → (Fin 1 → Bool))
    (u : Fin 2 → Bool) (v : Fin 1 → Bool) (c : ℚ) (hc : correlationMatrix S u v = c) :
    statistics S u v = ((c : ℝ), (c : ℝ), ((c : ℝ) + 1) / 2, (c : ℝ) / 2) := by
  obtain ⟨hf, hcorr, hp, hbias, hdouble⟩ :=
    signedMaskCorrelationMatrix_spec 2 1 (by decide) (by decide) S u v
  have hentry : (correlationMatrix S u v : ℝ) = (c : ℝ) :=
    congrArg (fun q : ℚ => (q : ℝ)) hc
  have hpval : (((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).map
      (fun x => parity u x ^^ parity v (S x))) false).toReal = ((c : ℝ) + 1) / 2 := by
    linarith [hp, hentry]
  have hbval : bias ((Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)).map
      (fun x => parity u x ^^ parity v (S x))) = (c : ℝ) / 2 := by
    linarith [hp, hbias, hdouble, hentry]
  simp only [statistics, Prod.mk.injEq]
  exact ⟨hf.symm.trans hentry, hcorr.symm.trans hentry, hpval, hbval⟩

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 0)) (fun _ => true) = (1, 1, 1, 1 / 2) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 0)) (fun _ => true) (1 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => !(x 0))
    (fun i => decide (i = 0)) (fun _ => true) = (-1, -1, 0, -(1 / 2)) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => !(x 0))
    (fun i => decide (i = 0)) (fun _ => true) (-1 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 1)) (fun _ => true) = (0, 0, 1 / 2, 0) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 1)) (fun _ => true) (0 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun _ => false) (fun _ => true) = (0, 0, 1 / 2, 0) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun _ => false) (fun _ => true) (0 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 0)) (fun _ => false) = (0, 0, 1 / 2, 0) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun i => decide (i = 0)) (fun _ => false) (0 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

example : statistics (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun _ => false) (fun _ => false) = (1, 1, 1, 1 / 2) := by
  have h := statistics_of_entry (fun x : Fin 2 → Bool => fun _ : Fin 1 => x 0)
    (fun _ => false) (fun _ => false) (1 : ℚ) (by
      simp only [correlationMatrix, walshMatrix, Matrix.of_apply,
        StatMech.Probability.bnt_sum_cons_split, Fintype.sum_bool, Fintype.sum_unique,
        parity, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      norm_num)
  norm_num at h
  exact h

end CSLibExtTest.ComputerScience.SignedMaskCorrelationMatrix
