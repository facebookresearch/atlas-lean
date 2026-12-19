/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.BilocalEntanglementSwapping
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

noncomputable section

open MeasureTheory Matrix BilocalSwapping
open scoped ENNReal Matrix

namespace BilocalSwappingExamples

/-- Fair binary response for the second setting. -/
private def fair : PMF Bool := PMF.ofFintype (fun _ ↦ (2 : ℝ≥0∞)⁻¹) (by
  rw [Fintype.sum_bool]; exact ENNReal.inv_two_add_inv_two)

/-- Deterministic zero for the first setting and an unbiased bit for the second. -/
private def response (x : Bool) (_ : Unit) : PMF Bool := if x then fair else PMF.pure false

-- Stochastic outer responses and a fixed pair of unequal Bob bits. Both square-root terms
-- contribute: I is negative, J positive, and the classical bound is saturated.
example : let T := bilocalCorrelator (Measure.dirac ()) (Measure.dirac ()) response
            (fun _ ↦ PMF.pure (true, false)) response
    firstWitness T = -1 / 4 ∧ secondWitness T = 1 / 4 := by
  dsimp only
  norm_num [firstWitness, secondWitness, bilocalCorrelator, signMean, fair, response,
    Fintype.sum_bool, Fintype.sum_prod_type, PMF.pure_apply, Measure.dirac_prod_dirac]

-- A qubit pair from the noisy singlet has negative off-diagonal coherence between 01 and 10.
-- The white-noise component has no such coherence. This distinguishes the singlet from Ψ+.
example : noisySinglet (3/4) (0, 1) (1, 0) = -3/8 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  norm_num [noisySinglet, bellProjector, Matrix.vecMulVec, Complex.real_smul, Matrix.one_apply,
    Complex.star_def, ← mul_inv, h]

-- Physical visibilities 3/4 and 4/5 give both witness values 3/10. Swapping one of the
-- outer settings changes the sign only for Bob's second bit, not for his first.
example : let T := swappingCorrelator (3/4) (4/5)
    firstWitness T = 3/10 ∧ secondWitness T = 3/10 ∧
      T false false true = 3/10 ∧ T false true true = -3/10 ∧
      1 < Real.sqrt |firstWitness T| + Real.sqrt |secondWitness T| := by
  obtain ⟨ht, hi, hj⟩ := swapping_values (3/4) (4/5)
  have hv := (violation_iff (by norm_num : (3/4 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (4/5 : ℝ) ∈ Set.Icc 0 1)).2 (by norm_num)
  dsimp only; exact ⟨by rw [hi]; norm_num, by rw [hj]; norm_num,
    by rw [ht]; norm_num, by rw [ht]; norm_num, hv⟩

-- Exactly at visibility product 1/2 the witness is one; equality is not a strict violation.
example : let T := swappingCorrelator 1 (1/2)
    Real.sqrt |firstWitness T| + Real.sqrt |secondWitness T| = 1 := by
  obtain ⟨_, hi, hj⟩ := swapping_values 1 (1/2)
  have h : Real.sqrt 4 = 2 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  dsimp only; rw [hi, hj]; norm_num [Real.sqrt_div, h]

end BilocalSwappingExamples
