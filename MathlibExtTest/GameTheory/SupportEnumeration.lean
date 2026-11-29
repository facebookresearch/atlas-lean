/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SupportEnumeration

import Mathlib.Tactic

open MathlibExt.GameTheory.SupportEnumeration MathlibExt.GameTheory.LemkeHowsonWanted

/-- Support enumeration on matching pennies returns the uniform equilibrium, and
soundness turns it into a Nash equilibrium of the real game with weights `1/2, 1/2`. -/
example : ∃ (σ : Convexity.StdSimplex ℝ (Fin 2)) (τ : Convexity.StdSimplex ℝ (Fin 2)),
    (⇑σ.weights = fun _ => (1 / 2 : ℝ)) ∧ (⇑τ.weights = fun _ => (1 / 2 : ℝ)) ∧
      IsBimatrixNash (realMatrix matchingPenniesA) (realMatrix matchingPenniesB) σ τ := by
  obtain ⟨σ, τ, hσ, hτ, hnash⟩ := supportEnumeration_sound matchingPenniesOracle_lawful
    supportEnumeration_matchingPennies
  refine ⟨σ, τ, ?_, ?_, hnash⟩ <;> funext i <;> fin_cases i <;>
    simp [hσ, hτ]

/-- There are `(2^2 - 1) * (2^2 - 1) = 9` support pairs for a `2 × 2` game, each listed
once. -/
example : (supportPairs 2 2).length = 9 ∧ (supportPairs 2 2).Nodup := by
  refine ⟨?_, nodup_supportPairs⟩
  rw [length_supportPairs]
  norm_num

#print axioms SupportSystem.ratCast
#print axioms SupportSystem.exists_isBimatrixNash
#print axioms isBimatrixNash_iff_exists_supportSystem
#print axioms mem_supportPairs
#print axioms nodup_supportPairs
#print axioms length_supportPairs
#print axioms supportEnumeration_first_feasible
#print axioms supportEnumeration_sound
#print axioms isSome_of_isBimatrixNash
#print axioms isSome_supportEnumeration_iff
#print axioms matchingPenniesOracle_lawful
#print axioms supportEnumeration_matchingPennies
