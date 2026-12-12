/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.ImpulsiveGoodwinAffineFeedback
import Mathlib.Tactic.NormNum

/-!
# Tests for the impulsive Goodwin oscillator with local affine feedback

A non-degenerate instance with distinct positive clearance and transfer rates
(`b₁ = 1`, `b₂ = 2`, `b₃ = 3`, `g₁ = 4`, `g₂ = 5`), nonzero gain and basal level
(`k = 6`, `μ = 7`), constant frequency modulation `Φ ≡ 1` with bounds `1 / 2` and `2`,
and constant amplitude modulation `Ψ ≡ 2` with bounds `1` and `3`. The tests derive both
directions of the solution equivalence on this instance:
`DomainsTest.Biology.Physiology.ImpulsiveGoodwinAffineFeedback.matrixForm_of_solution` turns a
componentwise solution into the matrix flow, the matrix jump and the shared firing law,
and `DomainsTest.Biology.Physiology.ImpulsiveGoodwinAffineFeedback.solution_of_matrixForm` turns
the matrix data back into a componentwise solution. The output identity is evaluated on
the states `![1, 2, 3]` and `![2, -1, 4]`, and the zero-gain reduction on the same two
states with gain and basal level `k = μ = 0`.

Source: H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao,
"Impulsive model of endocrine regulation with a local continuous feedback",
Mathematical Biosciences 310 (2019), 128–135, https://doi.org/10.1016/j.mbs.2019.02.006.
Accepted-manuscript numbering: Section 2.1, Equations (1)–(5), including the bounds (4).
-/

@[expose] public section

namespace DomainsTest.Biology.Physiology.ImpulsiveGoodwinAffineFeedback

open WantedExt.Biology.ImpulsiveGoodwinAffineFeedbackWanted
open Filter Topology

private def testParams : Params where
  b₁ := 1
  b₂ := 2
  b₃ := 3
  g₁ := 4
  g₂ := 5
  k := 6
  μ := 7
  b₁_pos := by norm_num
  b₂_pos := by norm_num
  b₃_pos := by norm_num
  g₁_pos := by norm_num
  g₂_pos := by norm_num
  k_nonneg := by norm_num
  μ_nonneg := by norm_num

private noncomputable def testMod : Modulation where
  Φ := fun _ => 1
  Ψ := fun _ => 2
  Φ₁ := 1 / 2
  Φ₂ := 2
  Ψ₁ := 1
  Ψ₂ := 3
  Φ_monotone := monotone_const
  Ψ_antitone := antitone_const
  Φ₁_pos := by norm_num
  Φ_lt := by norm_num
  Ψ₁_pos := by norm_num
  Ψ_lt := by norm_num
  Φ_bounds := fun _ => ⟨by norm_num, by norm_num⟩
  Ψ_bounds := fun _ => ⟨by norm_num, by norm_num⟩

private def testParamsZeroGain : Params where
  b₁ := 1
  b₂ := 2
  b₃ := 3
  g₁ := 4
  g₂ := 5
  k := 0
  μ := 0
  b₁_pos := by norm_num
  b₂_pos := by norm_num
  b₃_pos := by norm_num
  g₁_pos := by norm_num
  g₂_pos := by norm_num
  k_nonneg := le_rfl
  μ_nonneg := le_rfl

private theorem matrixForm_of_solution (x : ℝ → Fin 3 → ℝ) (t amplitude : ℕ → ℝ)
    (h : IsSolution testParams testMod x t amplitude) :
    PulseConditions testMod x t amplitude ∧
      (∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (t n) (t (n + 1)) →
        HasDerivAt x ((A testParams).mulVec (x s) + testParams.μ • D) s) ∧
      ∀ n : ℕ, Tendsto x (𝓝[>] (t n)) (𝓝 (x (t n) + amplitude n • B)) :=
  (isSolution_iff_matrix testParams testMod x t amplitude).1.mp h

private theorem solution_of_matrixForm (x : ℝ → Fin 3 → ℝ) (t amplitude : ℕ → ℝ)
    (h : PulseConditions testMod x t amplitude ∧
      (∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (t n) (t (n + 1)) →
        HasDerivAt x ((A testParams).mulVec (x s) + testParams.μ • D) s) ∧
      ∀ n : ℕ, Tendsto x (𝓝[>] (t n)) (𝓝 (x (t n) + amplitude n • B))) :
    IsSolution testParams testMod x t amplitude :=
  (isSolution_iff_matrix testParams testMod x t amplitude).1.mpr h

private theorem output_sample : dotProduct C ![1, 2, 3] = (3 : ℝ) :=
  (isSolution_iff_matrix testParams testMod 0 0 0).2.1 _

private theorem output_sample_neg : dotProduct C ![2, -1, 4] = (4 : ℝ) :=
  (isSolution_iff_matrix testParams testMod 0 0 0).2.1 _

private theorem reduced_sample :
    (A testParamsZeroGain).mulVec ![1, 2, 3] + testParamsZeroGain.μ • D =
      ![-1, 0, 1] := by
  have h := (isSolution_iff_matrix testParamsZeroGain testMod 0 0 0).2.2 rfl rfl ![1, 2, 3]
  rw [h]
  funext i
  fin_cases i <;> simp [testParamsZeroGain] <;> norm_num

private theorem reduced_sample_neg :
    (A testParamsZeroGain).mulVec ![2, -1, 4] + testParamsZeroGain.μ • D =
      ![-2, 10, -17] := by
  have h :=
    (isSolution_iff_matrix testParamsZeroGain testMod 0 0 0).2.2 rfl rfl ![2, -1, 4]
  rw [h]
  funext i
  fin_cases i <;> simp [testParamsZeroGain] <;> norm_num

end DomainsTest.Biology.Physiology.ImpulsiveGoodwinAffineFeedback
