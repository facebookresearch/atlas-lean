/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.CaseOnlyAdmixtureAssociation

/-! # Tests for the case-only admixture likelihood and statistic -/

open Domains.Biology.StatisticalGenetics.AdmixtureAssociation ProbabilityTheory
open scoped unitInterval

namespace DomainsTest.Biology.StatisticalGenetics.AdmixtureAssociation

private noncomputable def quarter : I := ⟨1 / 4, by constructor <;> norm_num⟩

private noncomputable def twoThirds : I := ⟨2 / 3, by constructor <;> norm_num⟩

-- Two cases with distinct genome-wide fractions and local counts one and two. The same odds
-- parameter occurs in both factors; under the null their masses are 3/8 and 4/9.
example : admLikelihood ![quarter, twoThirds] ![1, 2] 1 = 1 / 6 := by
  norm_num [admLikelihood, Fin.prod_univ_two, quarter, twoThirds, binomial_real_singleton,
    Nat.choose, Matrix.cons_val_zero, Matrix.cons_val_one]

example : admLikelihood ![quarter, twoThirds] ![1, 2] 3 = 18 / 49 := by
  norm_num [admLikelihood, Fin.prod_univ_two, admProb, quarter, twoThirds, binomial_real_singleton,
    Nat.choose, Matrix.cons_val_zero, Matrix.cons_val_one]

-- A single heterozygote achieves its optimum at Ω = 3; two copies approach their optimum only
-- in the limit. Both tests compare the optimum to the appropriate *null*, not to one.
example : admStat (n := 1) (fun _ => quarter) (fun _ => 1) = 2 * Real.log (4 / 3) := by
  rw [admStat, admProfile_single quarter (by norm_num [quarter]) (by norm_num [quarter])]
  norm_num [admLikelihood, quarter, binomial_real_singleton, Nat.choose]

example : admStat (n := 1) (fun _ => quarter) (fun _ => 0) = 2 * Real.log (16 / 9) := by
  rw [admStat, admProfile_single quarter (by norm_num [quarter]) (by norm_num [quarter])]
  norm_num [admLikelihood, quarter, binomial_real_singleton, Nat.choose]

example : admStat (n := 1) (fun _ => quarter) (fun _ => 2) = 2 * Real.log 16 := by
  rw [admStat, admProfile_single quarter (by norm_num [quarter]) (by norm_num [quarter])]
  norm_num [admLikelihood, quarter, binomial_real_singleton, Nat.choose]

-- At either endpoint the only supported count is deterministic, at every positive odds ratio.
example : admProb 0 3 0 = 1 ∧ admProb 1 3 2 = 1 := by
  norm_num [admProb, binomial_real_singleton, Nat.choose]

-- An impossible count has zero profile, not a positive alternative likelihood.
example : admProfile (n := 1) (fun _ => 0) (fun _ => 1) = 0 := by
  have h := admProfile_pos_iff (n := 1) (fun _ => 0) (fun _ => 1)
  have hle : admProfile (n := 1) (fun _ => 0) (fun _ => 1) ≤ 0 := by
    apply le_of_not_gt
    intro hp
    simpa using ((h.mp hp) 0).1 rfl
  exact le_antisymm hle ((admLikelihood_mem_Icc _ _ one_pos).1.trans (admProfile_mem_Icc _ _).1)

-- No observations: every likelihood is the empty product, so the statistic is zero.
example (θ : Fin 0 → I) (N : Fin 0 → Fin 3) : admStat θ N = 0 := by
  have h := admProfile_mem_Icc θ N
  have he : admProfile θ N = 1 := h.2.antisymm (by simpa [admLikelihood] using h.1)
  simp [admStat, he, admLikelihood]

end DomainsTest.Biology.StatisticalGenetics.AdmixtureAssociation
