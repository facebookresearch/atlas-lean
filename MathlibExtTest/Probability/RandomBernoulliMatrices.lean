/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomBernoulliMatrices.Main
import MathlibExt.Probability.SignMatrixSingularity

/-! # Tests for `MathlibExt.Probability.RandomBernoulliMatrices`

Small checks of the finite Bernoulli model, the Lévy concentration function, the threshold, the
smallest singular value, and the main theorems.
-/

namespace MathlibExtTest.Probability.RandomBernoulliMatrices

open MathlibExt.Probability.RandomBernoulliMatrices
open MathlibExt.Probability.RandomBernoulliMatricesWanted.RandomBernoulliMatrices

/-- The whole space has `bernProb` probability one, for every `p`. -/
example (p : ℝ) : bernProb (ι := Fin 3) p Set.univ = 1 :=
  wProb_univ _

/-- One coin with bias `p` shows `true` with probability `p`. -/
example (p : ℝ) : bernProb (ι := Fin 1) p {v | v 0} = p := by
  simp [bernProb, wProb, wWeight, Set.indicator_apply,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]

/-- The Lévy concentration function of a Bernoulli sum is at most one. -/
example (x : Fin 4 → ℝ) (t : ℝ) : levyConc (1 / 2) x t ≤ 1 :=
  levyConc_le_one (by norm_num) (by norm_num) x t

/-- The threshold `𝒯_p(x, L)` lies in `[0, 1]`. -/
example (p L : ℝ) (x : Fin 4 → ℝ) : 0 ≤ threshold p x L ∧ threshold p x L ≤ 1 :=
  ⟨threshold_nonneg p x L, threshold_le_one p x L⟩

/-- A matrix with no columns has smallest singular value `0`: there are no unit vectors. -/
example (M : Matrix (Fin 2) (Fin 0) ℝ) : σ_min M = 0 := by
  have : IsEmpty {x : EuclideanSpace ℝ (Fin 0) // ‖x‖ = 1} :=
    ⟨fun x => by simpa [Subsingleton.elim x.1 0] using x.2⟩
  exact Real.iInf_of_isEmpty _

/-- Theorem A at `p = 1/2`, `ε = 1/4`. -/
example : ∃ N > 0, ∃ C > 0, ∀ n ≥ N,
    ∀ (Ω : Type) (_mΩ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (B : Ω → Matrix (Fin n) (Fin n) ℝ)
      (_B_indep : ProbabilityTheory.iIndepFun (fun x : Fin n × Fin n ↦ (B · x.1 x.2)) P)
      (_B_bernoulli : ∀ i j, ProbabilityTheory.HasLaw (B · i j)
        (ProbabilityTheory.bernoulliMeasure 1 0 ⟨1 / 2, by norm_num⟩) P),
      ∀ s : ℝ, -1 ≤ s ∧ s ≤ 0 → ∀ t : ℝ, 0 < t →
        P.real {ω : Ω | σ_min (B ω + Matrix.of (fun _ _ ↦ s)) ≤ t / √n} ≤
          (1 - 1 / 2 + 1 / 4) ^ n + C * t := by
  obtain ⟨N, hN, C, hC, h⟩ := theorem_A (p := ⟨1 / 2, by norm_num⟩) (ε := 1 / 4)
    (by change (0 : ℝ) < 1 / 2; norm_num) (by change (1 / 2 : ℝ) ≤ 1 / 2; rfl) (by norm_num)
  exact ⟨N, hN, C, hC, fun n hn Ω mΩ P B hB hlaw => h n hn Ω mΩ P B hB hlaw⟩

open MathlibExt.Probability.SignMatrixSingularityOWR17469Problem006Wanted in
/-- The singularity probability of random sign matrices is `(1/2 + o(1))^n`. -/
example : signMatrixSingularitySharp :=
  signMatrixSingularitySharp_holds

end MathlibExtTest.Probability.RandomBernoulliMatrices
