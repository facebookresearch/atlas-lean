/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ZINBWaVE
import Mathlib.Tactic.NormNum

/-! # Checks for the ZINB-WaVE count law, sample variance and intercept shifts -/

noncomputable section

namespace Domains.Biology.Omics.ZINBWaVE.Tests

open ProbabilityTheory MeasureTheory
open scoped unitInterval

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- Structural zeros have probability one half here, but the observed zero has probability 3/4.
private theorem observedZero : (observedLaw half 1 1).real {0} = 3 / 4 := by
  rw [observedLaw_zero_atom half (by norm_num) (by norm_num)]
  norm_num [half]

-- Doubling the inverse dispersion at the same gate and mean changes the zero probability.
private theorem shiftedDispersion : (observedLaw half 2 1).real {0} = 13 / 18 := by
  rw [observedLaw_zero_atom half (by norm_num) (by norm_num)]
  norm_num [half, Real.rpow_two]

private theorem fractionalSizeVariance :
    variance (fun k : ℕ => (k : ℝ)) (observedLaw half (1 / 2) 2) = 6 := by
  rw [observedLaw_variance half (by norm_num) (by norm_num)]
  norm_num [half]

private theorem zeroMean : observedLaw half (1 / 2) 0 = Measure.dirac 0 :=
  observedLaw_zero_mean _ (by norm_num)

private def noDesign (n J : ℕ) : Design n J 0 0 :=
  ⟨0, 0, none, none, by simp, by simp⟩

private def offsetChannel {n J : ℕ} (O : Matrix (Fin n) (Fin J) ℝ) : Channel n J 0 0 0 :=
  ⟨0, 0, 0, O⟩

private def two : Parameters 1 2 0 0 0 :=
  ⟨0, offsetChannel (Matrix.of fun _ j => if j = 0 then 0 else Real.log 2),
    offsetChannel (Matrix.of fun _ j => -(Real.log (if j = 0 then 2 else 3))), fun _ => 0⟩

private def counts : Fin 1 × Fin 2 → ℕ := fun ij => ij.2.val

-- Two independent entries with means 1,2, sizes 1,1, gates 1/3,1/4 give masses 2/3 and 1/6.
private theorem twoCellAtom : (two.countLaw (noDesign 1 2)).real {counts} = 1 / 9 := by
  rw [Parameters.countLaw_atom, Fintype.prod_prod_type]
  norm_num [Fin.prod_univ_two, Parameters.atom, Parameters.gate, Parameters.mean, Parameters.size,
    Channel.predictor, counts, two, noDesign, offsetChannel, Matrix.of_apply, unitInterval.sigmoid,
    Real.sigmoid_def, negBinomialReal, ascPochhammer_succ_eval, Real.exp_log]

-- Empty arrays have one atom of mass one, even though there are no entries.
private theorem emptyArray (P : Parameters 0 2 0 0 0) (y : Fin 0 × Fin 2 → ℕ) :
    (P.countLaw (noDesign 0 2)).real {y} = 1 := by simp [Parameters.countLaw_atom]

-- The second row of each coefficient matrix is penalized, the first is the marked intercept.
private def design : Design 2 3 2 2 where
  X := Matrix.of fun i a => if a = 0 then 1 else i.val + 1
  V := Matrix.of fun j b => if b = 0 then 1 else j.val + 1
  xIntercept := some 0
  vIntercept := some 0
  x_ones := by rintro _ h; cases h; simp
  v_ones := by rintro _ h; cases h; simp

private def channel (q : ℝ) : Channel 2 3 2 2 1 where
  beta := Matrix.of fun a j => if a = 0 then j.val else q
  gamma := Matrix.of fun b i => if b = 0 then i.val else 2 * q
  alpha := Matrix.of fun _ j => q + j.val
  offset := Matrix.of fun i j => i.val - (j.val : ℝ)

private def model : Parameters 2 3 2 2 1 :=
  ⟨Matrix.of (fun i _ => i.val + 1), channel 1, channel (-1), fun j => j.val⟩

-- Distinct loadings, a nonzero offset and the transposed gene term on a rectangular design.
private theorem rectangularPredictors :
    model.nb.predictor design model.W 1 2 = 16 ∧ model.zi.predictor design model.W 1 2 = -4 := by
  norm_num [model, design, channel, Channel.predictor, Matrix.mul_apply, Fin.sum_univ_two,
    Function.swap]

private def weights : Weights := ⟨2, 2, 2, 2, 2⟩

-- Squared sums: beta 6, gamma 16, W 5, alpha (14+2), sample variance 1.
private theorem markedPenalty : model.penalty design weights (by decide) = 44 := by
  norm_num [Parameters.penalty, rowsSq, model, design, channel, weights, dispersionVariance,
    Fin.sum_univ_two, Fin.sum_univ_three]

-- Constant columns alone do not exempt a row. With distinct weights the same coefficients
-- cost 122 if their intercepts are marked and 136 if they are not.
private def unmarked : Design 2 3 2 2 :=
  ⟨design.X, design.V, none, none, by simp, by simp⟩

private theorem weight_and_mark_check :
    model.penalty design ⟨2, 4, 6, 8, 10⟩ (by decide) = 122 ∧
    model.penalty unmarked ⟨2, 4, 6, 8, 10⟩ (by decide) = 136 := by
  norm_num [Parameters.penalty, rowsSq, model, design, channel, unmarked, dispersionVariance,
    Fin.sum_univ_two, Fin.sum_univ_three]

private theorem separateGauges (y : Fin 2 × Fin 3 → ℕ) :
    (model.shift 0 0 7 (-3)).penalizedLogLikelihood design weights (by decide) y =
      model.penalizedLogLikelihood design weights (by decide) y :=
  model.penalizedLogLikelihood_shift design weights (by decide) rfl rfl _ _ y

-- The unbiased two-gene statistic is 2, not the population variance 1.
private theorem unbiasedVariance :
    dispersionVariance (fun j : Fin 2 => (2 : ℝ) * j.val) (by decide) = 2 := by
  norm_num [dispersionVariance, Fin.sum_univ_two]

-- Refactoring W to twice W and halving *both* loadings preserves both predictor products but
-- alters the quadratic cost (W costs four times as much, each loading costs one quarter).
private def scaled : Parameters 2 3 2 2 1 :=
  { model with W := (2 : ℝ) • model.W,
               nb := { model.nb with alpha := (1 / 2 : ℝ) • model.nb.alpha },
               zi := { model.zi with alpha := (1 / 2 : ℝ) • model.zi.alpha } }

private theorem refactor_same_law : scaled.countLaw design = model.countLaw design := by
  apply model.countLaw_refactor
  all_goals simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem refactor_different_cost : scaled.penalty design weights (by decide) = 47 := by
  norm_num [Parameters.penalty, rowsSq, scaled, model, design, channel, weights, dispersionVariance,
    Fin.sum_univ_two, Fin.sum_univ_three]

-- A common log-size shift from zero to log 2 has zero dispersion penalty in both cases, yet the
-- entire all-zero array changes likelihood even with two genes and finite predictors.
private def flat (z : ℝ) : Parameters 1 2 0 0 0 :=
  ⟨0, offsetChannel 0, offsetChannel 0, fun _ => z⟩

private theorem logSizeShift_changes_likelihood :
    (flat 0).logLikelihood (noDesign 1 2) (fun _ => 0) ≠
      (flat (Real.log 2)).logLikelihood (noDesign 1 2) (fun _ => 0) := by
  have ha := (flat 0).countLaw_atom_pos (noDesign 1 2) (fun _ => 0)
  have hb := (flat (Real.log 2)).countLaw_atom_pos (noDesign 1 2) (fun _ => 0)
  unfold Parameters.logLikelihood
  apply (Real.log_injOn_pos.ne_iff (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)).2
  norm_num [Parameters.countLaw_atom, Fintype.prod_prod_type, Fin.prod_univ_two, Parameters.atom,
    flat, noDesign, offsetChannel, Parameters.gate, Parameters.mean, Parameters.size,
    Channel.predictor, unitInterval.sigmoid, Real.sigmoid_def, negBinomialReal_zero,
    Real.exp_log, Real.rpow_two]

end Domains.Biology.Omics.ZINBWaVE.Tests

end
