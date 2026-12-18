/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.InterventionRenewalModel
import Mathlib.Tactic.NormNum

/-!
# Tests for the renewal model of intervention effects
-/

namespace DomainsTest.Biology.Epidemiology.InterventionRenewalModel

open Domains.Biology.Epidemiology.InterventionRenewalModel
open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal

variable {Ω L I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω} {R₀ : L → ℝ}
  {β : I → ℝ} {x : I → ℤ → L → ℝ} {σR : ℝ≥0} {πGI pC : ℕ → ℝ} {pD : L → ℕ → ℝ}
  {ε : ℕ → L → Ω → ℝ} {εN : ℤ → L → Ω → ℝ} {R z Nbar N yC yD : ℤ → L → Ω → ℝ}

-- Activating a single intervention `i` multiplies the reproduction number by `exp (-β i)`.
example [DecidableEq I] {R R' R₀' zt : ℝ} {x₀ : I → ℝ} (i : I)
    (hR : R = R₀' * (∏ j, exp (-(β j * Function.update x₀ i 0 j))) * exp zt)
    (hR' : R' = R₀' * (∏ j, exp (-(β j * Function.update x₀ i 1 j))) * exp zt) :
    R' = R * exp (-β i) := by
  have h := (reproduction_eq_mul_exp_neg_sum (S := {i}) hR hR'
    (fun j hj => by simp [Function.update_of_ne (Finset.notMem_singleton.mp hj)])
    (fun j hj => by simp [Finset.mem_singleton.mp hj])
    (fun j hj => by simp [Finset.mem_singleton.mp hj])).1
  simpa using h

-- On days 21 to 27 the walk has moved twice, on days 14 and 21.
example (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    (l : L) (ω : Ω) : z 21 l ω = ε 0 l ω + ε 1 l ω := by
  rw [walk_eq_sum hM 21 l ω, show ((21 : ℤ) / 7 - 1).toNat = 2 by norm_num,
    Finset.sum_range_succ, Finset.sum_range_one]

-- On day 27, the variance is `2 σ_R²`; on day 13, before the first move, it is `0`.
example
    (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD) (l : L) :
    variance (z 27 l) μ = 2 * (σR : ℝ) ^ 2 ∧ variance (z 13 l) μ = 0 := by
  rw [variance_walk hM 27 l, variance_walk hM 13 l, show (27 : ℤ) / 7 = 3 by norm_num,
    show (13 : ℤ) / 7 = 1 by norm_num, Int.card_Icc, Int.card_Icc]
  norm_num
  ring

-- With constant expected infections (`r = 0`) and generation-interval weights of total `1`, the
-- reproduction number is `1`.
example (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    {l : L} {ω : Ω} {C : ℝ} (hC : C ≠ 0) (hconst : ∀ t : ℤ, Nbar t l ω = C)
    (hπ : ∑ τ ∈ Icc (1 : ℕ) 32, πGI τ = 1) {t : ℤ} (ht : 0 ≤ t) : R t l ω = 1 := by
  have h := (reproduction_eq_of_exponential_growth hM (r := 0) hC (by simpa using hconst) ht).2.1
  simpa [hπ] using h

-- A single generation interval of one day (`π_GI(1) = 1`, the other weights `0`) and growth rate
-- `r` give the Euler–Lotka reproduction number of a fixed generation interval, `e^r`.
example (hM : IsInterventionRenewalModel μ R₀ β x σR πGI pC pD ε εN R z Nbar N yC yD)
    {l : L} {ω : Ω} {C r : ℝ} (hC : C ≠ 0) (hexp : ∀ t : ℤ, Nbar t l ω = C * exp (r * t))
    (hπ : ∀ τ, πGI τ = if τ = 1 then 1 else 0) {t : ℤ} (ht : 0 ≤ t) : R t l ω = exp r := by
  have h := (reproduction_eq_of_exponential_growth hM hC hexp ht).2.2
  have hg : (∑ τ ∈ Icc (1 : ℕ) 32, ENNReal.ofReal (πGI τ) • Measure.dirac (τ : ℝ)) =
      Measure.dirac (1 : ℝ) := by
    rw [Finset.sum_eq_single 1 (fun τ _ hτ => by simp [hπ, hτ]) (by simp)]
    simp [hπ]
  rw [h, hg, MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber_dirac, mul_one]

end DomainsTest.Biology.Epidemiology.InterventionRenewalModel
