/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SequenceGaugeRegularizers
import Mathlib.Tactic.NormNum

/-!
# Tests for gauge regularizers that induce Gaussian-process priors

* Binary sequences of length `2` have `3 ^ 2 = 9` subsequence features.
* The feature with no positions matches every sequence; a feature with one position matches the
  sequences with that character there.
* Some subspace is a linear gauge, and for it and the kernel `K = 1` there is a regularizer that
  induces the prior `N(0, 1)`.
-/

open Matrix Domains.Biology.ComputationalBiology.SequenceGaugeRegularizers

/-- Binary sequences of length `2` have `9` subsequence features. -/
example : Fintype.card (SubsequenceFeature Bool 2) = 9 := by
  rw [card_subsequenceFeature]
  simp

/-- The feature with no positions matches every sequence. -/
example (x : Fin 2 → Bool) (s : (∅ : Finset (Fin 2)) → Bool) :
    designMatrix Bool 2 x ⟨∅, s⟩ = 1 := by
  have h : (fun i : (∅ : Finset (Fin 2)) => x i) = s := Subsingleton.elim _ _
  simp only [designMatrix, h, ↓reduceIte]

/-- The feature "`true` at position `0`" matches the sequence `(true, false)`. -/
example : designMatrix Bool 2 ![true, false] ⟨{0}, fun _ => true⟩ = 1 := by
  have h : (fun i : ({0} : Finset (Fin 2)) => (![true, false] : Fin 2 → Bool) i) =
      fun _ => true := by
    funext i
    have hi : (i : Fin 2) = 0 := Finset.mem_singleton.1 i.2
    simp [hi]
  simp only [designMatrix, h, ↓reduceIte]

/-- The feature "`true` at position `1`" does not match the sequence `(true, false)`. -/
example : designMatrix Bool 2 ![true, false] ⟨{1}, fun _ => true⟩ = 0 := by
  have h : ¬((fun i : ({1} : Finset (Fin 2)) => (![true, false] : Fin 2 → Bool) i) =
      fun _ => true) := by
    intro h
    have := congrFun h ⟨1, Finset.mem_singleton_self 1⟩
    simp at this
  simp only [designMatrix, h, ↓reduceIte]

/-- Some subspace is a linear gauge, and for it and the kernel `K = 1` some matrix is a gauge
regularizer that induces the prior `N(0, 1)`. -/
example : ∃ Θ : Submodule ℝ (SubsequenceFeature Bool 2 → ℝ), IsLinearGauge Bool 2 Θ ∧
    ∃ Λ, IsGaugeRegularizer Bool 2 Θ Λ ∧ InducesPrior Bool 2 Λ 1 := by
  obtain ⟨Θ, hΘ⟩ := Submodule.exists_isCompl (gaugeFreedoms Bool 2)
  exact ⟨Θ, hΘ.symm, exists_isGaugeRegularizer_and_inducesPrior Bool 2 hΘ.symm PosDef.one⟩

/-- In a linear gauge, the landscape `x ↦ 1` has exactly one representative. -/
example (Θ : Submodule ℝ (SubsequenceFeature Bool 2 → ℝ)) (hΘ : IsLinearGauge Bool 2 Θ) :
    ∃! θ, θ ∈ Θ ∧ designMatrix Bool 2 *ᵥ θ = fun _ => 1 :=
  existsUnique_mem_designMatrix_mulVec Bool 2 hΘ _
