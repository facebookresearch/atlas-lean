/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GeneralizedWignerMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tests for generalized Wigner matrices and stochastic domination

Every family of complex random variables is stochastically dominated by its own modulus, the
sure event holds with overwhelming probability, and the zero matrix has zero variance profile.

Source: L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class
of random matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2.
-/

namespace MathlibExtTest.Probability.GeneralizedWignerMatrix

open MeasureTheory MetaMathlibExt.GeneralizedWigner

noncomputable section

example {U : ℕ → Type*} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (X : ∀ N, U N → Ω N → ℂ) :
    IsStochasticallyDominatedUniformly P X (fun N u ω => ‖X N u ω‖₊) := by
  intro ε hε D _
  refine ⟨1, fun N hN u => ?_⟩
  have hset : {ω | (N : ℝ) ^ ε * ((‖X N u ω‖₊ : NNReal) : ℝ) < ‖X N u ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, coe_nnNorm]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hN) hε.le
    nlinarith [norm_nonneg (X N u ω)]
  rw [hset, measure_empty]
  exact zero_le

example {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] :
    HoldsWithOverwhelmingProbability P (fun _ => Set.univ) := by
  intro D _
  refine ⟨0, fun N _ => ?_⟩
  rw [measure_univ]
  have h := Real.rpow_nonneg (Nat.cast_nonneg N) (-D)
  exact ENNReal.ofReal_le_one.mpr (by linarith)

example {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N)) (N : ℕ)
    (i j : Fin N) :
    entryVariance P (fun N (_ : Ω N) => (0 : Matrix (Fin N) (Fin N) ℂ)) N i j = 0 := by
  simp [entryVariance]

end

end MathlibExtTest.Probability.GeneralizedWignerMatrix
