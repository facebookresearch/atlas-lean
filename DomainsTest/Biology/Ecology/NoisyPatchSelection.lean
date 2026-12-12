/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.NoisyPatchSelection
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Ecology.NoisyPatchSelection`

Two-patch landscapes with `κ = (1, 1)` and the identity as noise covariance:
* with `μ = (1, 1)`, the strategy `(1/2, 1/2)` is a mixed ESS, the pure strategy `e_0` is not, and
  `(1/2, 1/2)` invades `e_0` at the rate `1/2`;
* with `μ = (1, -1)`, `e_0` is a pure ESS;
* with `μ = (1, -1/2)`, `e_0` is an ESS although the source's strict inequality for the pure case
  fails: equality holds.
A one-patch landscape, where the only strategy is an ESS when it persists.
-/

namespace DomainsTest.Biology.Ecology.NoisyPatchSelection

open Matrix MathlibExt.Biology.Dynamics.AsymmetricESS Domains.Biology.Ecology.NoisyPatchSelection
  Domains.Biology.Ecology.NoisyPatchSelection.NoisyPatchModel

-- A two-patch landscape with `κ = (1, 1)` and identity noise covariance.
private noncomputable def twoPatch (μ₀ μ₁ : ℝ) : NoisyPatchModel (Fin 2) :=
  ⟨![μ₀, μ₁], ![1, 1], 1⟩

private theorem twoPatch_κ (μ₀ μ₁ : ℝ) : ∀ i, 0 < (twoPatch μ₀ μ₁).κ i := fun i => by
  fin_cases i <;> simp [twoPatch]

private theorem twoPatch_σ (μ₀ μ₁ : ℝ) : (twoPatch μ₀ μ₁).σ.PosDef := PosDef.one

-- The first patch alone persists when `μ₀ > 1/2`.
private theorem twoPatch_persists {μ₀ μ₁ : ℝ} (h : 1 / 2 < μ₀) :
    ∃ β, IsMixed β ∧ 0 < (twoPatch μ₀ μ₁).stochasticGrowthRate β := by
  refine ⟨Pi.single 0 1, isMixed_single 0, ?_⟩
  simp [twoPatch, stochasticGrowthRate, dotProduct, Fin.sum_univ_two]
  linarith

-- `(1/2, 1/2)` is a mixed ESS of the symmetric landscape.
example : (twoPatch 1 1).IsESS ![1 / 2, 1 / 2] := by
  refine ((twoPatch 1 1).isESS_characterization (twoPatch_κ 1 1) (twoPatch_σ 1 1)
    (twoPatch_persists (by norm_num))).2.1 _ ⟨fun i => by fin_cases i <;> norm_num, by
      simp [Fin.sum_univ_two]; norm_num⟩ fun i => ?_
  fin_cases i <;>
    simp [twoPatch, competitionInner, dotProduct, mulVec, Fin.sum_univ_two] <;>
    norm_num

-- The pure strategy `e_0` is not an ESS of the symmetric landscape.
example : ¬(twoPatch 1 1).IsESS (Pi.single 0 1) := by
  rw [((twoPatch 1 1).isESS_characterization (twoPatch_κ 1 1) (twoPatch_σ 1 1)
    (twoPatch_persists (by norm_num))).2.2.1 0]
  intro h
  have := h 1 (by decide)
  simp [twoPatch] at this
  norm_num at this

-- `(1/2, 1/2)` invades `e_0` in the symmetric landscape, at the rate `1/2`.
example : (twoPatch 1 1).invasionRate (Pi.single 0 1) ![1 / 2, 1 / 2] = 1 / 2 := by
  simp [invasionRate, stochasticGrowthRate, competitionInner, twoPatch, dotProduct,
    Fin.sum_univ_two]
  norm_num

-- `e_0` is a pure ESS when `μ = (1, -1)`.
example : (twoPatch 1 (-1)).IsESS (Pi.single 0 1) := by
  rw [((twoPatch 1 (-1)).isESS_characterization (twoPatch_κ 1 (-1)) (twoPatch_σ 1 (-1))
    (twoPatch_persists (by norm_num))).2.2.1 0]
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · simp [twoPatch]
    norm_num

-- With `μ = (1, -1/2)`, `e_0` is an ESS, but the source's strict inequality fails at `j = 1`.
example : (twoPatch 1 (-1 / 2)).IsESS (Pi.single 0 1) ∧
    ¬((twoPatch 1 (-1 / 2)).μ 1 - (twoPatch 1 (-1 / 2)).σ 1 1 / 2 <
      -((twoPatch 1 (-1 / 2)).σ 1 1 / 2) + (twoPatch 1 (-1 / 2)).σ 0 1 -
        (twoPatch 1 (-1 / 2)).σ 0 0 / 2) := by
  refine ⟨?_, by simp [twoPatch]; norm_num⟩
  rw [((twoPatch 1 (-1 / 2)).isESS_characterization (twoPatch_κ _ _) (twoPatch_σ _ _)
    (twoPatch_persists (by norm_num))).2.2.1 0]
  intro j hj
  fin_cases j
  · exact absurd rfl hj
  · simp [twoPatch]
    norm_num

-- A one-patch landscape.
private noncomputable def onePatch : NoisyPatchModel (Fin 1) := ⟨![1], ![1], 1⟩

-- In a one-patch landscape the only strategy is an ESS when it persists.
example : onePatch.IsESS (Pi.single 0 1) := by
  have hpers : ∃ β, IsMixed β ∧ 0 < onePatch.stochasticGrowthRate β :=
    ⟨Pi.single 0 1, isMixed_single 0, by
      simp [onePatch, stochasticGrowthRate, dotProduct]; norm_num⟩
  rw [(onePatch.isESS_characterization (fun i => by fin_cases i; simp [onePatch]) PosDef.one
    hpers).2.2.1 0]
  intro j hj
  exact absurd (Subsingleton.elim j 0) hj

end DomainsTest.Biology.Ecology.NoisyPatchSelection
