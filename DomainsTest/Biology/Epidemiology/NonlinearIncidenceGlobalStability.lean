/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.NonlinearIncidenceGlobalStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.NormNum

/-!
# Tests for global stability with concave nonlinear incidence

The bilinear incidence `h(S) = S`, `g(I) = I` satisfies the adapted incidence hypotheses, with
`g'(0) = 1`, so `R₀ = 1 / (δ + μ)`:

* for `μ = δ = 1`, `R₀ = 1/2`, and the disease-free equilibrium `(1, 0)` is globally stable;
* for `μ = 1` and `δ = 0`, `R₀ = 1`, the boundary case, which the theorem includes;
* the bound `g(I) ≤ g'(0) I` for `I ≥ 0`;
* for `μ = 1/2` and `δ = 0`, `R₀ = 2`, and the endemic equilibrium `(1/2, 1/2)` is globally
  stable;
* in the SEIR model with `μ = δ = θ = 1`, `R₀ = 1/4`, and the disease-free equilibrium `(1, 0, 0)`
  is the only one and is globally stable;
* in the SEIR model with `μ = 1/2`, `δ = 3/10` and `θ = 2`, `R₀ = 1`, the boundary case;
* in the SEIR model with `μ = 1/2`, `δ = 0` and `θ = 2`, `R₀ = 8/5`, and the endemic equilibrium
  `(5/8, 3/40, 3/10)` is the only one with `I > 0` and is globally stable.

The saturating incidence `h(S) = S`, `g(I) = I / (1 + I)`, with a strictly concave `g`, satisfies
the adapted incidence hypotheses too, with `g'(0) = 1`:

* for `μ = δ = 1`, `R₀ = 1/2`, and the disease-free equilibrium `(1, 0)` is globally stable;
* the concavity bound reads `I / (1 + I) ≤ I` for `I ≥ 0`;
* (4.5): `g(J) I ≤ g(I) J` for `0 < I ≤ J`;
* for `μ = 1/2` and `δ = 0`, `R₀ = 2`, and the endemic equilibrium `(2/3, 1/3)`, where
  `(1 - I) / (1 + I) = 1/2`, is globally stable;
* in the SEIR model with `μ = δ = θ = 1`, `R₀ = 1/4`, and the disease-free equilibrium `(1, 0, 0)`
  is globally stable;
* in the SEIR model with `μ = 1/2`, `δ = 0` and `θ = 2`, `R₀ = 8/5`, and the endemic equilibrium
  `(3/4, 1/20, 1/5)` is globally stable.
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

-- `R₀ = 2`: the endemic equilibrium `(1/2, 1/2)` is the only one with `I > 0` and is globally
-- stable.
example : GloballyStable (sirField (fun S : ℝ => S) (fun I : ℝ => I) (1 / 2) 0)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2} {x | 0 ≤ x.1 ∧ 0 < x.2} (1 / 2, 1 / 2) := by
  obtain ⟨e, -, -, -, huniq, hstab⟩ := sir_endemic_globallyStable _ _ (1 / 2) 0
    incidence_bilinear (by norm_num) le_rfl (by rw [sirR0, slopeAtZero_id]; norm_num)
  rwa [huniq (1 / 2, 1 / 2) (by norm_num) (by norm_num) (by ext <;> norm_num [sirField])]

-- SEIR, `R₀ = 1/4`: the disease-free equilibrium is the only one and is globally stable.
example : (∀ e : ℝ × ℝ × ℝ, 0 ≤ e.1 → 0 ≤ e.2.1 → 0 ≤ e.2.2 →
      seirField (fun S : ℝ => S) (fun I : ℝ => I) 1 1 1 e = 0 → e = (1, 0, 0)) ∧
    GloballyStable (seirField (fun S : ℝ => S) (fun I : ℝ => I) 1 1 1)
      {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} (1, 0, 0) :=
  seir_diseaseFree_globallyStable _ _ 1 1 1 incidence_bilinear one_pos zero_le_one one_pos
    (by rw [seirR0, slopeAtZero_id]; norm_num)

-- SEIR, `R₀ = 1` for `μ = 1/2`, `δ = 3/10` and `θ = 2`: the boundary case.
example : GloballyStable (seirField (fun S : ℝ => S) (fun I : ℝ => I) (1 / 2) (3 / 10) 2)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} (1, 0, 0) :=
  (seir_diseaseFree_globallyStable _ _ (1 / 2) (3 / 10) 2 incidence_bilinear (by norm_num)
    (by norm_num) (by norm_num) (by rw [seirR0, slopeAtZero_id]; norm_num)).2

-- SEIR, `R₀ = 8/5` for `μ = 1/2`, `δ = 0` and `θ = 2`: the endemic equilibrium
-- `(5/8, 3/40, 3/10)` is the only one with `I > 0` and is globally stable.
example : GloballyStable (seirField (fun S : ℝ => S) (fun I : ℝ => I) (1 / 2) 0 2)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ 0 < x.2.1 + x.2.2} (5 / 8, 3 / 40, 3 / 10) := by
  obtain ⟨e, -, -, -, -, huniq, hstab⟩ := seir_endemic_globallyStable _ _ (1 / 2) 0 2
    incidence_bilinear (by norm_num) le_rfl (by norm_num)
    (by rw [seirR0, slopeAtZero_id]; norm_num)
  rwa [huniq (5 / 8, 3 / 40, 3 / 10) (by norm_num) (by norm_num) (by norm_num)
    (by ext <;> norm_num [seirField])]

/-! ### A saturating incidence -/

private theorem hasDerivAt_saturating {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun I : ℝ => I / (1 + I)) (1 / (1 + x) ^ 2) x := by
  have h := (hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) hx
  convert h using 1
  field_simp
  ring

private theorem incidence_saturating : Incidence (fun S : ℝ => S) (fun I : ℝ => I / (1 + I)) where
  contDiffOn_h := contDiffOn_id
  contDiffOn_g := contDiffOn_id.div (contDiffOn_const.add contDiffOn_id) fun I hI => by
    have : (0 : ℝ) ≤ I := hI
    positivity
  h_zero := rfl
  g_zero := by simp
  strictMonoOn_h := strictMono_id.strictMonoOn _
  strictMonoOn_g := fun x hx y hy hxy => by
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    change x / (1 + x) < y / (1 + y)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  concaveOn_g := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx y hy hxy => ?_)
    · have : (0 : ℝ) ≤ x := hx
      exact (hasDerivAt_saturating (by positivity)).continuousAt.continuousWithinAt
    · rw [interior_Ici] at hx
      have : (0 : ℝ) < x := hx
      exact (hasDerivAt_saturating (by positivity)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hx hy
      have hx' : (0 : ℝ) < x := hx
      have hy' : (0 : ℝ) < y := hy
      rw [(hasDerivAt_saturating (by positivity)).deriv,
        (hasDerivAt_saturating (by positivity)).deriv]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by linarith) (by linarith) 2)

private theorem slopeAtZero_saturating : slopeAtZero (fun I : ℝ => I / (1 + I)) = 1 := by
  rw [slopeAtZero, ((hasDerivAt_saturating (by norm_num)).hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 0 (mem_Ici.2 le_rfl))]
  norm_num

-- `R₀ = 1/2`: the disease-free equilibrium is globally stable.
example : GloballyStable (sirField (fun S : ℝ => S) (fun I : ℝ => I / (1 + I)) 1 1)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2} (1, 0) :=
  (sir_diseaseFree_globallyStable _ _ 1 1 incidence_saturating one_pos zero_le_one
    (by rw [sirR0, slopeAtZero_saturating]; norm_num)).2

-- The concavity bound `I / (1 + I) ≤ I`.
example (I : ℝ) (hI : 0 ≤ I) : I / (1 + I) ≤ I := by
  simpa [slopeAtZero_saturating] using incidence_saturating.g_le_slopeAtZero_mul hI

-- (4.5): `I / (1 + I)` divided by `I` does not increase.
example (I J : ℝ) (hI : 0 < I) (hIJ : I ≤ J) : J / (1 + J) * I ≤ I / (1 + I) * J :=
  incidence_saturating.g_mul_le_g_mul hI hIJ

-- `R₀ = 2`: the endemic equilibrium `(2/3, 1/3)` is globally stable.
example : GloballyStable (sirField (fun S : ℝ => S) (fun I : ℝ => I / (1 + I)) (1 / 2) 0)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2} {x | 0 ≤ x.1 ∧ 0 < x.2} (2 / 3, 1 / 3) := by
  obtain ⟨e, -, -, -, huniq, hstab⟩ := sir_endemic_globallyStable _ _ (1 / 2) 0
    incidence_saturating (by norm_num) le_rfl (by rw [sirR0, slopeAtZero_saturating]; norm_num)
  rwa [huniq (2 / 3, 1 / 3) (by norm_num) (by norm_num) (by ext <;> norm_num [sirField])]

-- SEIR, `R₀ = 1/4`: the disease-free equilibrium is globally stable.
example : GloballyStable (seirField (fun S : ℝ => S) (fun I : ℝ => I / (1 + I)) 1 1 1)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2} (1, 0, 0) :=
  (seir_diseaseFree_globallyStable _ _ 1 1 1 incidence_saturating one_pos zero_le_one one_pos
    (by rw [seirR0, slopeAtZero_saturating]; norm_num)).2

-- SEIR, `R₀ = 8/5` for `μ = 1/2`, `δ = 0` and `θ = 2`: the endemic equilibrium
-- `(3/4, 1/20, 1/5)` is globally stable.
example : GloballyStable (seirField (fun S : ℝ => S) (fun I : ℝ => I / (1 + I)) (1 / 2) 0 2)
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2}
    {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ 0 < x.2.1 + x.2.2} (3 / 4, 1 / 20, 1 / 5) := by
  obtain ⟨e, -, -, -, -, huniq, hstab⟩ := seir_endemic_globallyStable _ _ (1 / 2) 0 2
    incidence_saturating (by norm_num) le_rfl (by norm_num)
    (by rw [seirR0, slopeAtZero_saturating]; norm_num)
  rwa [huniq (3 / 4, 1 / 20, 1 / 5) (by norm_num) (by norm_num) (by norm_num)
    (by ext <;> norm_num [seirField])]

end DomainsTest.Biology.Epidemiology.NonlinearIncidenceGlobalStability
