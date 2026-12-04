/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BindingSitePartnershipNetwork
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the binding-site partnership network

Concrete parameters `ρ = 1`, `σ = 1/4`, `μ = 1/8`, so that `σ + 2μ = 1/2`: the free-site
fraction `F̄ = 1/2`; entries of the rate matrix; the free-site fraction and the population field of
concrete vectors; the occupancy `ε(a) = (4/7)(1 - e^{-7a/8})` and the occupancy probability of one
binding site; the stationary degree distribution `P = (4/15, 7/15, 4/15)` for `n = 2`, with
`q = (0, 8/15, 7/15)` and `Q = (0, 7/15, 8/15)`; and, as a non-vacuity witness for the balance
equations, the explicit non-constant solution for `n = 1` started with no partnerships, whose
free-site fraction `F(t) = (2 + e^{-3t/2}) / (4 - e^{-3t/2})` tends to `1/2`.
-/

open Real Filter Set Matrix Finset
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.BindingSitePartnershipNetwork

open Domains.Biology.Epidemiology.BindingSitePartnershipNetwork ProbabilityTheory

/-! ### The equilibrium free-site fraction and the occupancy -/

-- `F̄ = 1/2` at `ρ = 1`, `σ = 1/4`, `μ = 1/8`, where `(σ + 2μ)(4ρ + σ + 2μ) = 9/4`.
theorem stationaryFreeSiteFraction_quarter_eighth :
    stationaryFreeSiteFraction 1 (1 / 4) (1 / 8) = 1 / 2 := by
  have h : √((1 / 4 + 2 * (1 / 8)) * (4 * 1 + 1 / 4 + 2 * (1 / 8)) : ℝ) = 3 / 2 := by
    rw [show ((1 / 4 + 2 * (1 / 8)) * (4 * 1 + 1 / 4 + 2 * (1 / 8)) : ℝ) = (3 / 2) ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [stationaryFreeSiteFraction, h]
  norm_num

/-- The occupancy at `F̄ = 1/2` is `ε(a) = (4/7)(1 - e^{-7a/8})`. -/
example (a : ℝ) :
    siteOccupancy 1 (1 / 4) (1 / 8) (1 / 2) a = 4 / 7 * (1 - exp (-(7 / 8) * a)) := by
  simp only [siteOccupancy]
  norm_num

/-! ### The rate matrix, the free-site fraction and the population field -/

/-- Rates for `n = 2` at `F = 1/2`: pairing `0 → 1` at `ρ F (n - 0) = 1`, dissolution `1 → 0` at
`σ + μ = 3/8`, the diagonal entry of state `1` is `-(1/2 + 3/8)`, and there is no jump `0 → 2`. -/
example : partnerRate 2 1 (1 / 4) (1 / 8) (1 / 2) 0 1 = 1 ∧
    partnerRate 2 1 (1 / 4) (1 / 8) (1 / 2) 1 0 = 3 / 8 ∧
    partnerRate 2 1 (1 / 4) (1 / 8) (1 / 2) 1 1 = -(7 / 8) ∧
    partnerRate 2 1 (1 / 4) (1 / 8) (1 / 2) 0 2 = 0 := by
  simp [partnerRate]
  norm_num

/-- With fractions `(1/4, 1/2, 1/4)` of individuals with `0, 1, 2` of `n = 2` sites occupied, half
of the binding sites are free. -/
example : freeSiteFraction 2 ![1 / 4, 1 / 2, 1 / 4] = 1 / 2 := by
  simp [freeSiteFraction, Fin.sum_univ_three]
  norm_num

/-- For `n = 1`, in a population with no partnerships every free site pairs at rate `ρ F = 1`. -/
example : populationField 1 1 (1 / 4) (1 / 8) ![1, 0] = ![-1, 1] := by
  have hF : freeSiteFraction 1 ![1, 0] = 1 := by
    simp [freeSiteFraction, Fin.sum_univ_two]
  ext k
  simp only [populationField, hF, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct]
  fin_cases k <;> simp [partnerRate]

/-! ### The theorem at concrete parameters -/

-- The stationary degree distribution for `n = 2`: `P = (4/15, 7/15, 4/15)`, from its total mass,
-- its free-site fraction `F̄ = 1/2` and the balance equation for individuals with two partners.
theorem stationaryDegreeDist_two :
    stationaryDegreeDist 2 1 (1 / 4) (1 / 8) 0 = 4 / 15 ∧
      stationaryDegreeDist 2 1 (1 / 4) (1 / 8) 1 = 7 / 15 ∧
      stationaryDegreeDist 2 1 (1 / 4) (1 / 8) 2 = 4 / 15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsum, hfree, heq, -⟩ :=
    stationary_degree_distribution (n := 2) (by norm_num) (ρ := 1) (σ := 1 / 4) (μ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  rw [stationaryFreeSiteFraction_quarter_eighth] at hfree
  have h2 := congrFun heq 2
  rw [populationField, hfree] at h2
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, partnerRate] at h2
  simp [Finset.sum_range_succ] at hsum
  simp [freeSiteFraction, Fin.sum_univ_three] at hfree
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The degree of a newly acquired partner for `n = 2`: `q = (0, 8/15, 7/15)`. -/
example : newPartnerDegreeDist 2 1 (1 / 4) (1 / 8) 0 = 0 ∧
    newPartnerDegreeDist 2 1 (1 / 4) (1 / 8) 1 = 8 / 15 ∧
    newPartnerDegreeDist 2 1 (1 / 4) (1 / 8) 2 = 7 / 15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hq, -⟩ :=
    stationary_degree_distribution (n := 2) (by norm_num) (ρ := 1) (σ := 1 / 4) (μ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h0, h1, -⟩ := stationaryDegreeDist_two
  refine ⟨rfl, ?_, ?_⟩
  · rw [hq 1 le_rfl, stationaryFreeSiteFraction_quarter_eighth]
    norm_num [h0]
  · rw [hq 2 (by norm_num), stationaryFreeSiteFraction_quarter_eighth]
    norm_num [h1]

/-- The degree at one end of a uniformly chosen partnership for `n = 2`: `Q = (0, 7/15, 8/15)`. -/
example : partnershipEndDegreeDist 2 1 (1 / 4) (1 / 8) 0 = 0 ∧
    partnershipEndDegreeDist 2 1 (1 / 4) (1 / 8) 1 = 7 / 15 ∧
    partnershipEndDegreeDist 2 1 (1 / 4) (1 / 8) 2 = 8 / 15 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hQ, -⟩ :=
    stationary_degree_distribution (n := 2) (by norm_num) (ρ := 1) (σ := 1 / 4) (μ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, h1, h2⟩ := stationaryDegreeDist_two
  refine ⟨?_, ?_, ?_⟩ <;> rw [hQ, stationaryFreeSiteFraction_quarter_eighth] <;> norm_num [h1, h2]

/-- A binding site that is free at age `0` is occupied at age `a ≥ 0` with probability
`(4/7)(1 - e^{-7a/8})` when the free-site fraction is `F̄ = 1/2`. -/
example (a : ℝ) (ha : 0 ≤ a) :
    ctmcTransition (partnerRate 1 1 (1 / 4) (1 / 8) (1 / 2)) a 0 1 =
      4 / 7 * (1 - exp (-(7 / 8) * a)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hsite, -⟩ :=
    stationary_degree_distribution (n := 2) (by norm_num) (ρ := 1) (σ := 1 / 4) (μ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  have h := hsite a ha
  rw [stationaryFreeSiteFraction_quarter_eighth] at h
  rw [h]
  simp only [siteOccupancy]
  norm_num

/-! ### A non-constant solution of the balance equations (`n = 1`) -/

-- `F(t) = (2 + e^{-3t/2}) / (4 - e^{-3t/2})`, the free-site fraction of the population for
-- `n = 1` that starts with no partnerships.
noncomputable def freeFractionFromEmpty (t : ℝ) : ℝ :=
  (2 + exp (-(3 / 2) * t)) / (4 - exp (-(3 / 2) * t))

-- The fractions `(F(t), 1 - F(t))` of individuals with `0` and `1` partners.
noncomputable def solutionFromEmpty (t : ℝ) : Fin 2 → ℝ :=
  ![freeFractionFromEmpty t, 1 - freeFractionFromEmpty t]

-- `F' = (1/2)(1 - F) - F²`, the closed equation at these parameters.
theorem hasDerivAt_freeFractionFromEmpty {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt freeFractionFromEmpty
      (1 / 2 * (1 - freeFractionFromEmpty t) - freeFractionFromEmpty t ^ 2) t := by
  have he : HasDerivAt (fun t => exp (-(3 / 2) * t)) (exp (-(3 / 2) * t) * (-(3 / 2) * 1)) t :=
    ((hasDerivAt_id t).const_mul (-(3 / 2))).exp
  have hle : exp (-(3 / 2) * t) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hd : (4 : ℝ) - exp (-(3 / 2) * t) ≠ 0 := by linarith
  refine ((he.const_add 2).div (he.const_sub 4) hd).congr_deriv ?_
  simp only [freeFractionFromEmpty]
  set e := exp (-(3 / 2) * t)
  field_simp
  ring

-- `(F, 1 - F)` solves the balance equations for `n = 1` on `[0, ∞)`.
theorem solutionFromEmpty_isSolution :
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt solutionFromEmpty
      (populationField 1 1 (1 / 4) (1 / 8) (solutionFromEmpty t)) (Ici 0) t := by
  intro t ht
  have hF := hasDerivAt_freeFractionFromEmpty ht
  have hfree : freeSiteFraction 1 (solutionFromEmpty t) = freeFractionFromEmpty t := by
    simp [freeSiteFraction, solutionFromEmpty]
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun k => ?_)
  rw [populationField, hfree]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.vecMul, dotProduct]
  fin_cases k
  · refine hF.congr_deriv ?_
    simp [solutionFromEmpty, partnerRate]
    ring
  · refine (hF.const_sub 1).congr_deriv ?_
    simp [solutionFromEmpty, partnerRate]
    ring

/-- The balance equations have the non-constant solution started with no partnerships, and its
free-site fraction tends to `F̄ = 1/2`, as the theorem says. -/
example : Tendsto freeFractionFromEmpty atTop (𝓝 (1 / 2)) := by
  obtain ⟨-, -, hlim, -⟩ :=
    stationary_degree_distribution (n := 1) le_rfl (ρ := 1) (σ := 1 / 4) (μ := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num)
  have h0 : solutionFromEmpty 0 = ![1, 0] := by
    ext k
    fin_cases k <;> simp [solutionFromEmpty, freeFractionFromEmpty] <;> norm_num
  have h := hlim solutionFromEmpty solutionFromEmpty_isSolution
    (fun k => by rw [h0]; fin_cases k <;> simp) (by rw [h0]; simp)
  rw [stationaryFreeSiteFraction_quarter_eighth] at h
  refine h.congr fun t => ?_
  simp [freeSiteFraction, solutionFromEmpty]

end DomainsTest.Biology.Epidemiology.BindingSitePartnershipNetwork
