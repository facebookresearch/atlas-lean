/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MoranEnvironment

/-! Tests for the Moran process with environment-dependent fitness: environments that satisfy the
hypotheses of the main results (non-vacuity witnesses), exact two-site values, two environments
with the same mass functions but different fixation probabilities, a homogeneous population of
three, and a population of one, which is neutral whatever its rates. -/

namespace DomainsTest.Biology.PopulationGenetics.MoranEnvironment

open Domains.Biology.PopulationGenetics.MoranEnvironment
open Finset

/-- Two sites, one in each environment, with mutant rates `a` and resident rates `b`. -/
noncomputable def twoSites (a0 a1 b0 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0)
    (hb1 : 0 < b1) : Environment 2 2 where
  size_pos := by norm_num
  env := id
  env_surjective := Function.surjective_id
  mutantRate := ![a0, a1]
  residentRate := ![b0, b1]
  mutantRate_pos i := by fin_cases i <;> simpa
  residentRate_pos i := by fin_cases i <;> simpa

/-- `a = (1, 3)`, `b = (2, 5)`. -/
noncomputable def E₁ : Environment 2 2 := twoSites 1 3 2 5 one_pos three_pos two_pos (by norm_num)

/-- `a = (1, 3)`, `b = (5, 2)`: the resident rates of `E₁` on the other sites. -/
noncomputable def E₂ : Environment 2 2 := twoSites 1 3 5 2 one_pos three_pos (by norm_num) two_pos

/-! ### Two sites -/

/-- Eq. (2.4a) for `E₁`: `ρ_A^2 = (1/6 + 3/5) / 2 = 23/60`. -/
example : E₁.fixationProb = 23 / 60 := by
  rw [Environment.fixationProb_two_sites]
  simp [E₁, twoSites]
  norm_num

/-- Eq. (2.4a) for `E₂`: `ρ_A^2 = (1/3 + 3/8) / 2 = 17/48`. -/
example : E₂.fixationProb = 17 / 48 := by
  rw [Environment.fixationProb_two_sites]
  simp [E₂, twoSites]
  norm_num

/-- Eq. (2.4b) for `E₁`: `ρ_A^2(g, f) = (2/5 + 5/6) / 2 = 37/60`. -/
example : E₁.swap.fixationProb = 37 / 60 := by
  rw [Environment.swap_fixationProb_two_sites]
  simp [E₁, twoSites]
  norm_num

theorem residentMass_twoSites (a0 a1 b0 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0)
    (hb1 : 0 < b1) (x : ℝ) :
    (twoSites a0 a1 b0 b1 ha0 ha1 hb0 hb1).residentMass x =
      (if b0 = x then 1 / 2 else 0) + (if b1 = x then 1 / 2 else 0) := by
  have hc : ∀ i, (twoSites a0 a1 b0 b1 ha0 ha1 hb0 hb1).siteCount i = 1 := by
    intro i; fin_cases i <;> rfl
  unfold Environment.residentMass
  rw [Finset.sum_filter, Fin.sum_univ_two, hc, hc]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  rfl

/-- `E₁` and `E₂` have the same mass functions. -/
example (x : ℝ) : E₁.mutantMass x = E₂.mutantMass x ∧ E₁.residentMass x = E₂.residentMass x := by
  refine ⟨rfl, ?_⟩
  rw [E₁, E₂, residentMass_twoSites, residentMass_twoSites, add_comm]

/-- The fixation probability is not a function of the two mass functions alone: `E₁` and `E₂`
have the same mass functions and different fixation probabilities. -/
example : E₁.fixationProb ≠ E₂.fixationProb := by
  rw [Environment.fixationProb_two_sites, Environment.fixationProb_two_sites]
  simp [E₁, E₂, twoSites]
  norm_num

/-- Two-site neutrality: `a = (1, 4)` and `b = (2, 2)` give `a_0 a_1 = b_0 b_1`. -/
example : (twoSites 1 4 2 2 one_pos (by norm_num) two_pos two_pos).IsNeutral := by
  rw [Environment.isNeutral_iff_two_sites]
  simp [twoSites]
  norm_num

/-- `E₁` is not neutral: `1 · 3 ≠ 2 · 5`. -/
example : ¬ E₁.IsNeutral := by
  rw [Environment.isNeutral_iff_two_sites]
  simp [E₁, twoSites]
  norm_num

/-! ### Homogeneous rates -/

/-- Three sites in two environments, with mutant rate `2` and resident rate `1` everywhere. -/
noncomputable def E₃ : Environment 3 2 where
  size_pos := by norm_num
  env := ![0, 0, 1]
  env_surjective i := by
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  mutantRate _ := 2
  residentRate _ := 1
  mutantRate_pos _ := two_pos
  residentRate_pos _ := one_pos

theorem E₃_meanMutantRate : E₃.meanMutantRate = 2 := by
  have hs : ∑ i, (E₃.siteCount i : ℝ) = 3 := E₃.sum_siteCount
  simp only [Environment.meanMutantRate]
  change (∑ i, (E₃.siteCount i : ℝ) * 2) / 3 = 2
  rw [← Finset.sum_mul, hs]
  norm_num

theorem E₃_meanResidentRate : E₃.meanResidentRate = 1 := by
  have hs : ∑ i, (E₃.siteCount i : ℝ) = 3 := E₃.sum_siteCount
  simp only [Environment.meanResidentRate]
  change (∑ i, (E₃.siteCount i : ℝ) * 1) / 3 = 1
  rw [← Finset.sum_mul, hs]
  norm_num

/-- The homogeneous hypotheses hold for `E₃` (non-vacuity witness), and
`ρ_A^3 = (1 - 1/2) / (1 - 1/8) = 4/7`. -/
example : E₃.fixationProb = 4 / 7 := by
  rw [E₃.fixationProb_of_homogeneous (fun _ => E₃_meanMutantRate.symm)
    (fun _ => E₃_meanResidentRate.symm), E₃_meanMutantRate, E₃_meanResidentRate]
  norm_num

/-- `E₃` is not neutral, since `ā = 2 ≠ 1 = b̄` and `N = 3 ≥ 2`. -/
example : ¬ E₃.IsNeutral := by
  rw [E₃.isNeutral_iff_of_homogeneous (by norm_num) (fun _ => E₃_meanMutantRate.symm)
    (fun _ => E₃_meanResidentRate.symm), E₃_meanMutantRate, E₃_meanResidentRate]
  norm_num

/-- From the set of sites `{0}` of `E₃`, the number of mutants moves to `2` with probability
`moranUp 2 3 1 = 2/4 · 2/3 = 1/3`. -/
example :
    ∑ T ∈ univ.filter (fun T : Finset (Fin 3) => T.card = 2), E₃.transition {0} T = 1 / 3 := by
  have h := E₃.sum_transition_card_eq_moranProb (fun _ => E₃_meanMutantRate.symm)
    (fun _ => E₃_meanResidentRate.symm) {0} 2
  norm_num [MathlibExt.Biology.PopulationGenetics.Moran.moranProb,
    MathlibExt.Biology.PopulationGenetics.Moran.moranUp, E₃_meanMutantRate,
    E₃_meanResidentRate] at h ⊢
  exact h

/-! ### A population of one -/

/-- One site, with mutant rate `2` and resident rate `1`. -/
noncomputable def E₄ : Environment 1 1 where
  size_pos := one_pos
  env := id
  env_surjective := Function.surjective_id
  mutantRate _ := 2
  residentRate _ := 1
  mutantRate_pos _ := two_pos
  residentRate_pos _ := one_pos

theorem E₄_siteCount : E₄.siteCount 0 = 1 := rfl

theorem E₄_meanMutantRate : E₄.meanMutantRate = 2 := by
  simp only [Environment.meanMutantRate, Fin.sum_univ_one, E₄_siteCount]
  change ((1 : ℕ) : ℝ) * 2 / ((1 : ℕ) : ℝ) = 2
  norm_num

theorem E₄_meanResidentRate : E₄.meanResidentRate = 1 := by
  simp only [Environment.meanResidentRate, Fin.sum_univ_one, E₄_siteCount]
  change ((1 : ℕ) : ℝ) * 1 / ((1 : ℕ) : ℝ) = 1
  norm_num

/-- With `N = 1` the mutant type is neutral although `ā = 2 ≠ 1 = b̄`: a single mutant already
occupies every site, so both fixation probabilities are `1`. This is why
`Environment.isNeutral_iff_of_homogeneous` assumes `N ≥ 2`. -/
example : E₄.IsNeutral ∧ E₄.meanMutantRate ≠ E₄.meanResidentRate := by
  refine ⟨?_, by rw [E₄_meanMutantRate, E₄_meanResidentRate]; norm_num⟩
  unfold Environment.IsNeutral
  rw [E₄.fixationProb_of_homogeneous (fun _ => E₄_meanMutantRate.symm)
      (fun _ => E₄_meanResidentRate.symm),
    E₄.swap.fixationProb_of_homogeneous (fun _ => E₄_meanResidentRate.symm)
      (fun _ => E₄_meanMutantRate.symm)]
  have hs1 : E₄.swap.meanMutantRate = 1 := E₄_meanResidentRate
  have hs2 : E₄.swap.meanResidentRate = 2 := E₄_meanMutantRate
  rw [E₄_meanMutantRate, E₄_meanResidentRate, hs1, hs2]
  norm_num

end DomainsTest.Biology.PopulationGenetics.MoranEnvironment
