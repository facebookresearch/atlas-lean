/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.AmplifierInitialization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for amplifiers under uniform and temperature initialization

* The star with three vertices and `r = 2`: the centre has temperature `2` and the leaves `1/2`;
  a single mutant fixes with probability `2/3` from a leaf and `5/12` from the centre, so
  `ρ(S_3, 2, U) = 7/12` and `ρ(S_3, 2, T) = 1/2`, on either side of `ρ(K_3, 2) = 4/7`.
* The temperatures of the star with four vertices sum to `4`.
* Two disjoint edges (two copies of `K_2`) form an isothermal graph that is not strongly connected,
  on which a single mutant never fixes.
* Neither the complete graphs nor the stars form a strong uniform amplifier, and the stars do not
  form a strong temperature amplifier.
-/

namespace DomainsTest.Biology.Ecology.AmplifierInitialization

open Filter Topology Finset Domains.Biology.Ecology.AmplifierInitialization
open Domains.Biology.Ecology.BdDbMoran (bdMatrix fixationProbFrom)
open WantedExt.Biology.Ecology.IsothermalTheoremWanted (moranFixation)

private theorem star3_leaf (v : Fin 3) (hv : v ≠ 0) :
    fixationProbFrom (bdMatrix (starWeights 3) 2) {v} = 2 / 3 := by
  obtain ⟨-, hleaf, -, -⟩ :=
    (Domains.Biology.Ecology.StarGraphMoran.fixationProb_starGraph (V := Fin 3) 0 two_pos).2.1
      (by norm_num)
  change fixationProbFrom (bdMatrix (starWeights (1 + 2)) 2) {v} = 2 / 3
  rw [fixationProbFrom_starWeights 1]
  rw [hleaf v hv]
  norm_num [Domains.Biology.Ecology.StarGraphMoran.hCentre,
    Domains.Biology.Ecology.StarGraphMoran.hLeaf]

private theorem star3_centre : fixationProbFrom (bdMatrix (starWeights 3) 2) {0} = 5 / 12 := by
  obtain ⟨-, -, hcentre, -⟩ :=
    (Domains.Biology.Ecology.StarGraphMoran.fixationProb_starGraph (V := Fin 3) 0 two_pos).2.1
      (by norm_num)
  change fixationProbFrom (bdMatrix (starWeights (1 + 2)) 2) {0} = 5 / 12
  rw [fixationProbFrom_starWeights 1]
  rw [hcentre]
  norm_num [Domains.Biology.Ecology.StarGraphMoran.hCentre,
    Domains.Biology.Ecology.StarGraphMoran.hLeaf]

example : uniformFixation (starWeights 3) 2 = 7 / 12 := by
  simp only [uniformFixation, Fin.sum_univ_three, star3_centre, star3_leaf 1 (by decide),
    star3_leaf 2 (by decide)]
  norm_num

example : temperatureFixation (starWeights 3) 2 = 1 / 2 := by
  obtain ⟨ht0, htl, -⟩ := star_fixation.1 3 le_rfl
  simp only [temperatureFixation, Fin.sum_univ_three, star3_centre, star3_leaf 1 (by decide),
    star3_leaf 2 (by decide), ht0 0 rfl, htl 1 (by decide), htl 2 (by decide)]
  norm_num

example : moranFixation 2 3 = 4 / 7 := by norm_num [moranFixation]

example : ∑ h, temperature (starWeights 4) h = 4 :=
  sum_temperature fun i => by
    fin_cases i <;> simp only [starWeights, Fin.sum_univ_four] <;> norm_num [Fin.ext_iff]

example : (∀ h, temperature (twoCliques 2) h = 1) ∧ uniformFixation (twoCliques 2) 3 = 0 ∧
    temperatureFixation (twoCliques 2) 3 = 0 := by
  obtain ⟨-, -, ht, -, hfix⟩ := twoCliques_fixation (m := 2) le_rfl
  exact ⟨ht, (hfix 3 (by norm_num)).2⟩

example : ¬ ∀ i j : Fin (2 * 2), ∃ k : ℕ, 0 < (twoCliques 2 ^ k) i j := by
  obtain ⟨-, -, -, hz, -⟩ := twoCliques_fixation (m := 2) le_rfl
  intro h
  obtain ⟨k, hk⟩ := h ⟨0, by norm_num⟩ ⟨2, by norm_num⟩
  rw [hz _ _ (by norm_num) (by norm_num) k] at hk
  exact lt_irrefl _ hk

example : ¬ IsStrongUniformAmplifier (fun i => i + 2) (fun i => completeWeights (i + 2)) := by
  rintro ⟨-, h⟩
  have hK := complete_fixation (r := 2) two_pos (by norm_num)
  have h1 : Tendsto (fun i : ℕ => moranFixation 2 (i + 2)) atTop (𝓝 1) :=
    (h 2 one_lt_two).congr fun i => ((hK.1 (i + 2) (by omega)).2.2.1)
  have h2 := (hK.2 one_lt_two).comp (tendsto_add_atTop_nat 2)
  have := tendsto_nhds_unique h1 h2
  norm_num at this

example : ¬ IsStrongUniformAmplifier (fun i => i + 3) (fun i => starWeights (i + 3)) := by
  rintro ⟨-, h⟩
  have h2 := (star_fixation.2.1 2 one_lt_two).1.comp (tendsto_add_atTop_nat 3)
  have := tendsto_nhds_unique (h 2 one_lt_two) h2
  norm_num at this

example : ¬ IsStrongTemperatureAmplifier (fun i => i + 3) (fun i => starWeights (i + 3)) := by
  rintro ⟨-, h⟩
  have h2 := (star_fixation.2.1 2 one_lt_two).2.comp (tendsto_add_atTop_nat 3)
  have := tendsto_nhds_unique (h 2 one_lt_two) h2
  norm_num at this

end DomainsTest.Biology.Ecology.AmplifierInitialization
