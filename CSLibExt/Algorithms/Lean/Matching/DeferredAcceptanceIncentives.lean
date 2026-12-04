/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyRankings
public import MathlibExt.GameTheory.Matching.StableMechanismIncentives

/-! An order-report mechanism evaluated by the repository's actual DA, with a functional
bridge to dominant truthfulness for every proposer, for arbitrary strict profiles and reports. -/
@[expose] public section

namespace Cslib.Algorithms.Lean.Matching.GaleShapley
open MathlibExt.Combinatorics.Matching.GaleShapley
open MathlibExt.GameTheory.Matching.StableMechanism
open MathlibExt.GameTheory.Matching.StableMechanismIncentivesWanted

/-- Interpret each full strict preference order as its unique ranking before running DA. -/
noncomputable def orderDAMechanism (n : ℕ) : MatchingMechanism (Fin n) (Fin n) :=
  fun mp wp => gsMatching (fun m => (rankingEquiv n).symm (mp m)) (fun w => (rankingEquiv n).symm
      (wp w))

theorem orderDAMechanism_optimal {n : ℕ} (mp : MPrefs (Fin n) (Fin n)) (wp
    : WPrefs (Fin n) (Fin n)) :
    IsManOptimalStable mp wp (orderDAMechanism n mp wp) := by
  let σ := fun m => (rankingEquiv n).symm (mp m)
  let τ := fun w => (rankingEquiv n).symm (wp w)
  have hσ : mprefs σ = mp := funext fun m => (rankingEquiv n).apply_symm_apply (mp m)
  have hτ : wprefs τ = wp := funext fun w => (rankingEquiv n).apply_symm_apply (wp w)
  change IsManOptimalStable mp wp (gsMatching σ τ)
  rw [← hσ, ← hτ]
  exact isManOptimalStable_gsMatching σ τ

/-- For any true order and any strict report, holding all others' reports fixed, no proposer
obtains a strictly better partner by misreporting to the actual algorithm. -/
theorem orderDAMechanism_truthful {n : ℕ} (m : Fin n)
    : IsTruthfulDominantForMan (orderDAMechanism n) m :=
  isTruthfulDominantForMan_of_isManOptimalStable _ orderDAMechanism_optimal m

/-- There is no size-indexed family that always produces a stable matching on every strict
profile and is dominant-strategy truthful for both sides at every size. -/
theorem not_exists_all_sizes_stable_strategyproof :
    ¬ ∃ f : (n : ℕ) → MatchingMechanism (Fin n) (Fin n),
      ∀ n, IsStableMechanism (f n) ∧ IsStrategyProof (f n) := by
  rintro ⟨f,h⟩
  exact not_exists_stable_strategyProof ⟨f 3, h 3⟩

end Cslib.Algorithms.Lean.Matching.GaleShapley
