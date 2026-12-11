/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationStructure.AdmixtureCrossValidation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for the cross-validated choice of the number of ancestral populations

Closed checks:
- the deviance at the three genotypes for the prediction `μ = 1`: `d(1, 1) = 0` and
  `d(0, 1) = d(2, 1) = 2 log 2`, and `deviance_nonneg_and_eq_zero_iff` at `μ = 1 / 2`;
- with no entry masked, the masked log-likelihood of a one-individual, one-SNP instance with
  uniform parameters is its admixture log-likelihood;
- with no observed entry, every prediction error is `0`, so both numbers of the grid `{1, 2}` are
  cross-validated choices, as `exists_isCrossValidatedChoice` also gives.

The definitions are real-valued and not executable.
-/

@[expose] public section

namespace Cslib.Bioinformatics.PopulationStructure.AdmixtureEM

open Real

/-! ## The deviance -/

example : deviance 1 1 = 0 := by norm_num [deviance]

example : deviance 0 1 = 2 * log 2 := by norm_num [deviance]

example : deviance 2 1 = 2 * log 2 := by norm_num [deviance]

example : 0 ≤ deviance 0 (1 / 2) ∧ deviance 0 (1 / 2) ≠ 0 := by
  have h := deviance_nonneg_and_eq_zero_iff 0 (μ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨h.1, fun h0 => ?_⟩
  have := h.2.1 h0
  norm_num at this

/-! ## Uniform parameters -/

/-- One individual and one SNP, with ancestry `1 / k` from each of `k` populations and reference
frequency `1 / 2`. -/
noncomputable def uniform (k : ℕ) (hk : 0 < k) : Params (Fin 1) (Fin 1) (Fin k) where
  Q _ _ := 1 / k
  F _ _ := 1 / 2
  Q_pos _ _ := by positivity
  Q_sum _ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  F_pos _ _ := by norm_num
  F_lt_one _ _ := by norm_num

example (g : Fin 1 → Fin 1 → Fin 3) :
    maskedLogLik g Finset.univ (uniform 2 two_pos).Q (uniform 2 two_pos).F =
      admixtureLogLik g (uniform 2 two_pos) :=
  maskedLogLik_univ g _

/-! ## No observed entry -/

/-- The uniform fit for each number `k ∈ {1, 2}` and each fold. -/
noncomputable def uniformFit (v : ℕ) :
    (k : ({1, 2} : Finset ℕ)) → Fin v → Params (Fin 1) (Fin 1) (Fin k) :=
  fun k _ => uniform k (by
    rcases k with ⟨k, hk⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num)

example (g : Fin 1 → Fin 1 → Fin 3) (fold : Fin 1 × Fin 1 → Fin 2) :
    IsCrossValidatedChoice g ∅ fold {1, 2} (uniformFit 2) ⟨2, by simp⟩ ∧
      IsCrossValidatedChoice g ∅ fold {1, 2} (uniformFit 2) ⟨1, by simp⟩ := by
  refine ⟨⟨fun k m θ => by simp [maskedLogLik], fun k => by simp [predictionError]⟩,
    ⟨fun k m θ => by simp [maskedLogLik], fun k => by simp [predictionError]⟩⟩

example (g : Fin 1 → Fin 1 → Fin 3) (fold : Fin 1 × Fin 1 → Fin 2) :
    ∃ k₀, IsCrossValidatedChoice g ∅ fold {1, 2} (uniformFit 2) k₀ :=
  exists_isCrossValidatedChoice g ∅ fold {1, 2} ⟨1, by simp⟩ (uniformFit 2)
    fun k m θ => by simp [maskedLogLik]

end Cslib.Bioinformatics.PopulationStructure.AdmixtureEM
