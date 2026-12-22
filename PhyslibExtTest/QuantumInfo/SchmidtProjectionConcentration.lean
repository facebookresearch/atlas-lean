/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.SchmidtProjectionConcentration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Finset SchmidtConcentration Complex
open scoped Matrix ComplexConjugate

namespace SchmidtConcentrationExamples

-- A two-pair block with p=1/4 yields one bit in its middle branch and zero in the others.
-- Its expected yield is therefore 3/8 bits, neither one bit nor twice the input binary entropy.
example : bornProbability 2 (1/4) 1 = 3/8 ∧ meanLogRank (1/4) 2 = 3/8 := by
  constructor
  · rw [(outcome_probability (by norm_num : (1/4 : ℝ) ∈ Set.Icc 0 1) 2 1).1]; norm_num
  · have hs (f : Fin (2+1) → ℝ) : ∑ k, f k = f 0 + f 1 + f 2 := Fin.sum_univ_three f
    rw [meanLogRank, hs]; norm_num [Nat.choose, Real.logb_self_eq_one]

-- Three possible residual Schmidt labels need not represent a power-of-two number of levels.
example : let C := (Real.sqrt (bornProbability 3 (1/3) 2))⁻¹ •
      (weightProjector 3 2 * inputState 3 (1/3))
    bornProbability 3 (1/3) 2 = 2/9 ∧ C * Cᴴ = (1/3 : ℝ) • weightProjector 3 2 := by
  intro C
  have hp : (1/3 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hb : bornProbability 3 (1/3) 2 = 2/9 := by rw [(outcome_probability hp 3 2).1]; norm_num
  refine ⟨hb, ?_⟩
  have hr := (maximal_branch hp 3 2 (by rw [hb]; norm_num)).2.1
  simpa only [C, show (Nat.choose 3 (2 : Fin 4).val : ℝ) = 3 by norm_num, one_div] using hr

-- The two different words of weight one retain their joint coherence after projection. The
-- displayed off-diagonal joint density entry connects the matching pairs (x,x) and (y,y).
example : let x : Finset (Fin 2) := {0}; let y : Finset (Fin 2) := {1}
    let C := (Real.sqrt (bornProbability 2 (1/4) 1))⁻¹ •
      (weightProjector 2 1 * inputState 2 (1/4))
    C x x * conj (C y y) = 1/2 ∧ C x y = 0 ∧ (C * Cᴴ) x x = 1/2 := by
  intro x y C
  have hp : (1/4 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hb := (outcome_probability hp 2 1).1
  have hpos : 0 < bornProbability 2 (1/4) 1 := by rw [hb]; norm_num
  obtain ⟨hc, hr, _, _⟩ := maximal_branch hp 2 1 hpos
  change C = _ at hc; change C * Cᴴ = _ at hr
  rw [hr, hc]; norm_num [x, y, weightProjector, Matrix.smul_apply, Matrix.diagonal_apply,
    Nat.choose, Complex.real_smul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt]

-- When a pair is unentangled, the only nonzero branch lies at the appropriate extreme weight.
example : bornProbability 4 0 0 = 1 ∧ bornProbability 4 0 2 = 0 ∧
    bornProbability 4 1 4 = 1 ∧ bornProbability 4 1 2 = 0 := by
  have hz := fun k : Fin 5 ↦ (outcome_probability (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1) 4 k).1
  have ho := fun k : Fin 5 ↦ (outcome_probability (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) 4 k).1
  rw [hz, hz, ho, ho]; norm_num

end SchmidtConcentrationExamples
