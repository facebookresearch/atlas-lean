/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LogisticSIRThresholdBelyakov
import Mathlib.Tactic.NormNum

/-!
# Tests for the logistic SIR threshold and Belyakov transition

Concrete positive parameters exercise equilibrium exhaustiveness, the subthreshold regime,
equilibrium collision, the stable node and focus regimes, and the vanishing discriminant.

Sources: J. P. S. Maurício de Carvalho and A. A. Rodrigues, "SIR model with vaccination:
bifurcation analysis", arXiv:2211.16339 (2022), Section 5 (the case without vaccination),
Lemma 2, https://doi.org/10.48550/arXiv.2211.16339. Published version: Qualitative Theory
of Dynamical Systems 22(3) (2023), article 105,
https://doi.org/10.1007/s12346-023-00802-2; locators above refer to the arXiv version.
-/

namespace DomainsTest.Biology.Epidemiology.LogisticSIRThresholdBelyakov

open WantedExt.Biology.Epidemiology.LogisticSIRThresholdBelyakovWanted
open MathlibExt.Biology.Dynamics.PlanarStability

private noncomputable def parameters (a : ℝ) (ha : 0 < a) : Params where
  A := a
  β := 1
  μ := 1
  d := 1
  g := 1
  A_pos := ha
  β_pos := by norm_num
  μ_pos := by norm_num
  d_pos := by norm_num
  g_pos := by norm_num

example :
    let p := parameters (3 / 2) (by norm_num)
    p.field p.trivialEq = 0 ∧ p.field p.diseaseFreeEq = 0 ∧ p.field p.endemicEq = 0 ∧
      (∀ z, p.field z = 0 → z = p.trivialEq ∨ z = p.diseaseFreeEq ∨ z = p.endemicEq) ∧
      ¬ (0 < p.endemicEq.1 ∧ 0 < p.endemicEq.2) ∧
      linearType (p.jacobian p.trivialEq).trace (p.jacobian p.trivialEq).det = .saddle ∧
      IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace (p.jacobian p.diseaseFreeEq).det ∧
      ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace (p.jacobian p.trivialEq).det ∧
      ¬ IsLinearlyStable (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det := by
  let p := parameters (3 / 2) (by norm_num)
  have hR : p.R₀ < 1 := by norm_num [p, parameters, Params.R₀, Params.sigma]
  have hpos : 0 < p.R₀ := by norm_num [p, parameters, Params.R₀, Params.sigma]
  obtain ⟨h0, h1, h2, hall, hquad, hsaddle, hstable, _, _, _, _, _, hexclusive, _⟩ :=
    Params.threshold_belyakov p
  refine ⟨h0, h1, h2, hall, ?_, hsaddle hpos, hstable hR, (hexclusive hR).2.1,
    (hexclusive hR).2.2⟩
  rw [hquad]
  exact not_lt_of_gt hR

example :
    let p := parameters 3 (by norm_num)
    p.endemicEq = p.diseaseFreeEq := by
  let p := parameters 3 (by norm_num)
  have hR : p.R₀ = 1 := by norm_num [p, parameters, Params.R₀, Params.sigma]
  exact (Params.threshold_belyakov p).2.2.2.2.2.2.2.2.1 hR

example :
    let p := parameters (10 / 3) (by norm_num)
    (0 < p.endemicEq.1 ∧ 0 < p.endemicEq.2) ∧
      linearType (p.jacobian p.diseaseFreeEq).trace
        (p.jacobian p.diseaseFreeEq).det = .saddle ∧
      linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det = .stableNode ∧
      IsLinearlyStable (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det ∧
      ¬ IsLinearlyStable (p.jacobian p.trivialEq).trace (p.jacobian p.trivialEq).det ∧
      ¬ IsLinearlyStable (p.jacobian p.diseaseFreeEq).trace
        (p.jacobian p.diseaseFreeEq).det := by
  let p := parameters (10 / 3) (by norm_num)
  have hlo : 1 < p.R₀ := by norm_num [p, parameters, Params.R₀, Params.sigma]
  have hhi : p.R₀ < 1 + 1 / (4 * p.β) := by
    norm_num [p, parameters, Params.R₀, Params.sigma]
  obtain ⟨_, _, _, _, hquad, _, _, hsaddle, _, hnode, _, _, _, hexclusive⟩ :=
    Params.threshold_belyakov p
  exact ⟨hquad.2 hlo, hsaddle hlo, hnode ⟨hlo, hhi⟩, hexclusive hlo⟩

example :
    let p := parameters (15 / 4) (by norm_num)
    (p.jacobian p.endemicEq).trace ^ 2 = 4 * (p.jacobian p.endemicEq).det := by
  let p := parameters (15 / 4) (by norm_num)
  have hR : p.R₀ = 1 + 1 / (4 * p.β) := by
    norm_num [p, parameters, Params.R₀, Params.sigma]
  exact (Params.threshold_belyakov p).2.2.2.2.2.2.2.2.2.2.2.1 hR

example :
    let p := parameters 6 (by norm_num)
    linearType (p.jacobian p.endemicEq).trace (p.jacobian p.endemicEq).det = .stableFocus := by
  let p := parameters 6 (by norm_num)
  have hR : 1 + 1 / (4 * p.β) < p.R₀ := by
    norm_num [p, parameters, Params.R₀, Params.sigma]
  exact (Params.threshold_belyakov p).2.2.2.2.2.2.2.2.2.2.1 hR

end DomainsTest.Biology.Epidemiology.LogisticSIRThresholdBelyakov
