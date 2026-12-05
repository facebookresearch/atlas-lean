/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.EvolutionaryRescue

@[expose] public section

open Real Filter Topology Set MathlibExt.Probability.InhomogeneousLinearBirthDeath
open Domains.Biology.PopulationGenetics.EvolutionaryRescue

namespace DomainsTest.Biology.PopulationGenetics.EvolutionaryRescue

/-- A model in which the environment has already deteriorated for the wild type (`f_W = 0`,
`g_W = 1`), so that `N_W(t) = e^{-t} / 2` with `K = 1` (`N_W(0) = 1/2 ≤ K`), and the mutant has
constant fitness `1` and death rate `1 / 2`: a non-vacuity witness for `Model`. -/
noncomputable def witness : Model where
  K := 1
  fW := fun _ ↦ 0
  fM := fun _ ↦ 1
  gW := 1
  gM := 1 / 2
  NW := fun t ↦ exp (-t) / 2
  K_pos := one_pos
  fW_nonneg _ _ := le_rfl
  fM_nonneg _ _ := zero_le_one
  gW_nonneg := zero_le_one
  gM_nonneg := by norm_num
  continuousOn_fW := continuousOn_const
  continuousOn_fM := continuousOn_const
  NW_zero_pos := by norm_num
  NW_zero_le := by norm_num
  hasDerivWithinAt_NW t _ := by
    have := (hasDerivAt_neg t).exp.div_const 2
    convert this.hasDerivWithinAt using 1
    ring

/-- The birth rate `1 - e^{-u} / 2` of a mutant lineage of `witness` is nonnegative for
`u ≥ 0`, as in every model (`Model.mutantBirthRate_nonneg`). -/
example {u : ℝ} (hu : 0 ≤ u) : 0 ≤ witness.mutantBirthRate u := by
  have : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
  simp only [Model.mutantBirthRate, witness]
  linarith

/-- The wild type of the witness stays at or below the carrying capacity on `[0, ∞)`. -/
example {t : ℝ} (ht : 0 ≤ t) : witness.NW t ≤ witness.K := witness.NW_le_K ht

/-- Kendall's law of the mutant lineage of `witness` started at `t₀ ≥ 0` solves its master
equation: a non-vacuity witness for the hypothesis of `Model.fixationProb_spec`, from
`Model.isForwardSolution_prob_mutant`, which holds for every model. -/
lemma isForwardSolution_witness {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsForwardSolution witness.mutantBirthRate (fun _ ↦ witness.gM) t₀
      (prob witness.mutantBirthRate (fun _ ↦ witness.gM) t₀) :=
  witness.isForwardSolution_prob_mutant ht₀

/-- The first clause of `Model.fixationProb_spec` applies to the witness. -/
example {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Tendsto (fun t ↦ 1 - prob witness.mutantBirthRate (fun _ ↦ witness.gM) t₀ t 0) atTop
      (𝓝 (witness.fixationProb t₀)) :=
  witness.fixationProb_spec.1 t₀ ht₀ _ (isForwardSolution_witness ht₀)

/-- The second clause: a late mutant of the witness fixes with probability tending to
`1 - g_M / f_M = 1 / 2`. -/
example : Tendsto witness.fixationProb atTop (𝓝 (1 / 2)) := by
  have := witness.fixationProb_spec.2 1 one_pos (by norm_num [witness]) (fun _ _ ↦ rfl)
    tendsto_const_nhds one_pos
  convert this using 2
  norm_num [witness]

/-- The wild type of the witness vanishes. -/
example : Tendsto witness.NW atTop (𝓝 0) :=
  witness.tendsto_NW_atTop tendsto_const_nhds one_pos

/-- Without death, every mutant fixes. -/
example (M : Model) (h : M.gM = 0) (t₀ : ℝ) : M.fixationProb t₀ = 1 := by
  simp [Model.fixationProb, h]

/-- The fixation probability is Kendall's survival probability of the mutant lineage. -/
example (M : Model) (t₀ : ℝ) :
    M.fixationProb t₀ = survivalProb M.mutantBirthRate (fun _ ↦ M.gM) t₀ :=
  M.fixationProb_eq_survivalProb t₀

end DomainsTest.Biology.PopulationGenetics.EvolutionaryRescue
