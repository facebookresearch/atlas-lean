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
open MathlibExt.Probability.Causality (popVar popMean)
open scoped unitInterval

private def noDesign (n J : ℕ) : Design n J 0 0 :=
  ⟨0, 0, 0, 0, none, none, by simp, by simp⟩

private def twoDesign : Design 1 2 0 0 :=
  { noDesign 1 2 with
    meanOffset := Matrix.of fun _ j => if j = 0 then 0 else Real.log 2
    gateOffset := Matrix.of fun _ j => -(Real.log (if j = 0 then 2 else 3)) }

private def two : Parameters 1 2 0 0 0 := ⟨0, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, fun _ => 0⟩

-- At cell 0 and gene 0, changing the known mean offset from 0 to log 2 raises the NB mean
-- from 1 to 2. The fitted parameters and gate offset stay fixed, so dropout is unchanged.
private theorem fixedOffsets :
    let D : Design 1 2 0 0 := { twoDesign with meanOffset := Matrix.of fun _ _ => Real.log 2 }
    two.mean D 0 0 = 2 ∧ two.mean twoDesign 0 0 = 1 ∧ two.gate D 0 0 = two.gate twoDesign 0 0 := by
  dsimp only
  norm_num [Parameters.mean, Parameters.gate, two, twoDesign, noDesign, Channel.predictor,
    Real.exp_log]

private def counts : Fin 1 × Fin 2 → ℕ := fun ij => ij.2.val

-- For counts (0, 1) in two independent entries with NB means (1, 2), sizes (1, 1) and
-- dropout probabilities (1/3, 1/4), the cell masses are 2/3 and 1/6; the joint mass is 1/9.
private theorem twoCellAtom : (two.countLaw twoDesign).real {counts} = 1 / 9 := by
  rw [Parameters.countLaw_atom, Fintype.prod_prod_type]
  norm_num [Fin.prod_univ_two, Parameters.atom, Parameters.gate, Parameters.mean, Parameters.size,
    Channel.predictor, counts, two, twoDesign, noDesign, Matrix.of_apply, unitInterval.sigmoid,
    Real.sigmoid_def, negBinomialReal, ascPochhammer_succ_eval, Real.exp_log]

-- With zero cells, two genes and finite real parameters, the independent product has one
-- possible count array, of mass one.
private theorem emptyArray (P : Parameters 0 2 0 0 0) (y : Fin 0 × Fin 2 → ℕ) :
    (P.countLaw (noDesign 0 2)).real {y} = 1 := by simp [Parameters.countLaw_atom]

-- In this 2 × 3 design the first column of X and V is marked and consists of ones. In each
-- channel the first row of β and γ is exempt and the second is included in the squared sum.
private def design : Design 2 3 2 2 where
  X := Matrix.of fun i a => if a = 0 then 1 else i.val + 1
  V := Matrix.of fun j b => if b = 0 then 1 else j.val + 1
  meanOffset := Matrix.of fun i j => i.val - (j.val : ℝ)
  gateOffset := Matrix.of fun i j => i.val - (j.val : ℝ)
  xIntercept := some 0
  vIntercept := some 0
  x_ones := by rintro _ h; cases h; simp
  v_ones := by rintro _ h; cases h; simp

private def channel (q : ℝ) : Channel 2 3 2 2 1 where
  beta := Matrix.of fun a j => if a = 0 then j.val else q
  gamma := Matrix.of fun b i => if b = 0 then i.val else 2 * q
  alpha := Matrix.of fun _ j => q + j.val

private def model : Parameters 2 3 2 2 1 :=
  ⟨Matrix.of (fun i _ => i.val + 1), channel 1, channel (-1), fun j => j.val⟩

-- At zero-based cell 1 and gene 2 of this 2 × 3 model, Xβ, (Vγ)ᵀ, Wα and O contribute
-- (4, 7, 6, −1) to the NB predictor and (0, −5, 2, −1) to the dropout predictor.
private theorem rectangularPredictors :
    model.nb.predictor design model.W design.meanOffset 1 2 = 16 ∧
    model.zi.predictor design model.W design.gateOffset 1 2 = -4 := by
  norm_num [model, design, channel, Channel.predictor, Matrix.mul_apply, Fin.sum_univ_two,
    Function.swap]

private def weights : Weights := ⟨2, 2, 2, 2, 2⟩

-- For this 2 × 3 model, mark the first X and V columns and set all five weights to 2. The
-- squared sums for β, γ, W and the two loadings are 6, 16, 5 and 14+2. The gene log sizes
-- (0, 1, 2) have sample variance 1, giving total penalty 44.
private theorem markedPenalty : model.penalty design weights = 44 := by
  norm_num [Parameters.penalty, rowsSq, model, design, channel, weights, popVar, popMean,
    Fin.sum_univ_two, Fin.sum_univ_three]

-- In this 2 × 3 model with gene log sizes (0, 1, 2), take weights (β, γ, W, α, ζ) =
-- (2, 4, 6, 8, 10). The penalty is 122 with the first constant-one X and V columns marked,
-- and 136 with neither marked and all numeric inputs unchanged.
private def unmarked : Design 2 3 2 2 :=
  ⟨design.X, design.V, design.meanOffset, design.gateOffset, none, none, by simp, by simp⟩

private theorem weight_and_mark_check :
    model.penalty design ⟨2, 4, 6, 8, 10⟩ = 122 ∧
    model.penalty unmarked ⟨2, 4, 6, 8, 10⟩ = 136 := by
  norm_num [Parameters.penalty, rowsSq, model, design, channel, unmarked, popVar, popMean,
    Fin.sum_univ_two, Fin.sum_univ_three]

private theorem separateGauges (y : Fin 2 × Fin 3 → ℕ) :
    (model.shift 0 0 7 (-3)).penalizedLogLikelihood design weights y =
      model.penalizedLogLikelihood design weights y :=
  model.penalizedLogLikelihood_shift design weights rfl rfl _ _ y

-- For two gene log sizes (0, 2), squared deviations from the mean sum to 2. Division by
-- J−1 gives sample variance 2; division by J would give population variance 1.
private theorem unbiasedVariance :
    popVar (fun j : Fin 2 => (2 : ℝ) * j.val) = 2 := by
  norm_num [popVar, popMean, Fin.sum_univ_two]

-- Doubling W and halving both loadings preserves both products. In this 2 × 3 model with
-- both first intercepts marked, log sizes (0, 1, 2) and all five weights 2, the factor cost
-- rises from 5 to 20 and the combined loading cost falls from 16 to 4: the penalty goes from
-- 44 to 47. Other factorizations can have equal penalties before and after the same rescaling.
private def scaled : Parameters 2 3 2 2 1 :=
  { model with W := (2 : ℝ) • model.W,
               nb := { model.nb with alpha := (1 / 2 : ℝ) • model.nb.alpha },
               zi := { model.zi with alpha := (1 / 2 : ℝ) • model.zi.alpha } }

private theorem refactor_same_law : scaled.countLaw design = model.countLaw design := by
  apply model.countLaw_refactor
  all_goals simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem refactor_different_cost : scaled.penalty design weights = 47 := by
  norm_num [Parameters.penalty, rowsSq, scaled, model, design, channel, weights, popVar, popMean,
    Fin.sum_univ_two, Fin.sum_univ_three]

-- In a 1 × 2 all-zero count array, set both NB means to 1 and both dropout probabilities to
-- 1/2 (mean and gate predictors zero). Shifting both gene log sizes from 0 to log 2 leaves
-- their sample variance zero, but the joint zero mass changes from (3/4)² to (13/18)²,
-- so the observed log likelihood changes.
private def flat (z : ℝ) : Parameters 1 2 0 0 0 :=
  ⟨0, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, fun _ => z⟩

private theorem logSizeShift_changes_likelihood :
    (flat 0).logLikelihood (noDesign 1 2) (fun _ => 0) ≠
      (flat (Real.log 2)).logLikelihood (noDesign 1 2) (fun _ => 0) := by
  have ha := (flat 0).countLaw_atom_pos (noDesign 1 2) (fun _ => 0)
  have hb := (flat (Real.log 2)).countLaw_atom_pos (noDesign 1 2) (fun _ => 0)
  unfold Parameters.logLikelihood
  apply (Real.log_injOn_pos.ne_iff (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb)).2
  norm_num [Parameters.countLaw_atom, Fintype.prod_prod_type, Fin.prod_univ_two, Parameters.atom,
    flat, noDesign, Parameters.gate, Parameters.mean, Parameters.size,
    Channel.predictor, unitInterval.sigmoid, Real.sigmoid_def, negBinomialReal_zero,
    Real.exp_log, Real.rpow_two]

end Domains.Biology.Omics.ZINBWaVE.Tests

end
