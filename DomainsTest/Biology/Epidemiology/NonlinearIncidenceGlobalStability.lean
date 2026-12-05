/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for global stability with concave nonlinear incidence

The bilinear incidence `h(S) = S`, `g(I) = I` satisfies the adapted incidence hypotheses, with
`g'(0) = 1`, so `R₀ = 1 / (δ + μ)`:

* for `μ = δ = 1`, `R₀ = 1/2`, and the disease-free equilibrium `(1, 0)` is globally stable;
* for `μ = 1` and `δ = 0`, `R₀ = 1`, the boundary case, which the theorem includes;
* the bound `g(I) ≤ g'(0) I` for `I ≥ 0`.
-/

namespace DomainsTest.Biology.Epidemiology.NonlinearIncidenceGlobalStability

open Set
open Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability

private theorem incidence_bilinear : Incidence (fun S : ℝ => S) (fun I : ℝ => I) where
  contDiffOn_h := contDiffOn_id
  contDiffOn_g := contDiffOn_id
  h_zero := rfl
  g_zero := rfl
  strictMonoOn_h := strictMono_id.strictMonoOn _
  strictMonoOn_g := strictMono_id.strictMonoOn _
  concaveOn_g := concaveOn_id (convex_Ici 0)

private theorem slopeAtZero_id : slopeAtZero (fun I : ℝ => I) = 1 :=
  derivWithin_id' _ _ (uniqueDiffOn_Ici 0 0 (mem_Ici.2 le_rfl))

example : sirR0 (fun S : ℝ => S) (fun I : ℝ => I) 1 1 = 1 / 2 := by
  rw [sirR0, slopeAtZero_id]
  norm_num

-- `R₀ = 1/2`: the disease-free equilibrium is the only one and is globally stable.
example : (∀ e : ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2 →
      sirField (fun S : ℝ => S) (fun I : ℝ => I) 1 1 e = 0 → e = (1, 0)) ∧
    GloballyStable (sirField (fun S : ℝ => S) (fun I : ℝ => I) 1 1) {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
      {x | 0 ≤ x.1 ∧ 0 ≤ x.2} (1, 0) :=
  sir_diseaseFree_globallyStable _ _ 1 1 incidence_bilinear one_pos zero_le_one
    (by rw [sirR0, slopeAtZero_id]; norm_num)

-- `R₀ = 1`: the boundary case.
example : GloballyStable (sirField (fun S : ℝ => S) (fun I : ℝ => I) 1 0) {x | 0 ≤ x.1 ∧ 0 ≤ x.2}
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2} (1, 0) :=
  (sir_diseaseFree_globallyStable _ _ 1 0 incidence_bilinear one_pos le_rfl
    (by rw [sirR0, slopeAtZero_id]; norm_num)).2

-- The concavity bound, with equality for the bilinear incidence.
example (I : ℝ) (hI : 0 ≤ I) : (fun I : ℝ => I) I ≤ slopeAtZero (fun I : ℝ => I) * I :=
  incidence_bilinear.g_le_slopeAtZero_mul hI

end DomainsTest.Biology.Epidemiology.NonlinearIncidenceGlobalStability
