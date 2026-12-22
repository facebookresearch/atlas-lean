/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.GammaGompertzMakeham
import Mathlib.Tactic.NormNum

/-!
# Tests of gamma–Gompertz–Makeham frailty hazard

Concrete gamma moments and increasing, constant, decreasing, and homogeneous cohorts.
The increasing cohort also checks the ordinary derivative at age zero.

Source: N. Hartemink, T. I. Missov and H. Caswell, "Stochasticity, heterogeneity, and variance
in longevity in human populations", Theoretical Population Biology 114 (2017), 107–116,
§2 (Eqs. 1–3) and §3 (Eqs. 4–5), https://doi.org/10.1016/j.tpb.2017.01.001.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open WantedExt.Biology.GammaGompertzMakehamWanted

namespace DomainsTest.Biology.GammaGompertzMakeham

example : (∫ z, z ∂gammaMeasure 3 2) = 3 / 2 ∧
    variance id (gammaMeasure 3 2) = 3 / 4 := by
  have h := (gammaGompertzMakeham_marginalHazard 1 2 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
    3 2 (by norm_num) (by norm_num)
  norm_num at h
  exact ⟨h.1, h.2.1⟩

example : StrictMonoOn (marginalHazard 1 2 (1 / 3) (1 / 2)) (Ici 0) ∧
    Tendsto (marginalHazard 1 2 (1 / 3) (1 / 2)) atTop (𝓝 (13 / 3)) ∧
    HasDerivAt (marginalHazard 1 2 (1 / 3) (1 / 2)) (3 / 2) 0 ∧
    0 < deriv (marginalHazard 1 2 (1 / 3) (1 / 2)) 1 := by
  obtain ⟨_, _, _, _, _, _, _, hγ, _⟩ :=
    gammaGompertzMakeham_marginalHazard 1 2 (1 / 3) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hcalc, hlim, hinc, _, _⟩ := hγ (by norm_num)
  refine ⟨hinc (by norm_num), ?_, ?_, ((hcalc 1 (by norm_num)).2.1).2 (by norm_num)⟩
  · convert hlim using 1; norm_num
  · convert (hcalc 0 le_rfl).1 using 1; norm_num

example (x : ℝ) (hx : 0 ≤ x) :
    marginalHazard 2 3 (1 / 4) (3 / 2) x = 9 / 4 ∧
    deriv (marginalHazard 2 3 (1 / 4) (3 / 2)) x = 0 := by
  obtain ⟨_, _, _, _, _, _, _, hγ, _⟩ :=
    gammaGompertzMakeham_marginalHazard 2 3 (1 / 4) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hcalc, _, _, hconst, _⟩ := hγ (by norm_num)
  refine ⟨?_, ((hcalc x hx).2.2.1).2 (by norm_num)⟩
  convert hconst (by norm_num) x hx using 1; norm_num

example : StrictAntiOn (marginalHazard 2 1 0 1) (Ici 0) ∧
    marginalHazard 2 1 0 1 0 = 2 ∧
    Tendsto (marginalHazard 2 1 0 1) atTop (𝓝 1) ∧
    deriv (marginalHazard 2 1 0 1) 1 < 0 := by
  obtain ⟨_, _, _, _, _, _, hinit, hγ, _⟩ :=
    gammaGompertzMakeham_marginalHazard 2 1 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hcalc, hlim, _, _, hdec⟩ := hγ (by norm_num)
  refine ⟨hdec (by norm_num), ?_, ?_, ((hcalc 1 (by norm_num)).2.2.2).2 (by norm_num)⟩
  · simpa using hinit
  · simpa using hlim

example : cohortSurvival 2 1 0 1 1 = (2 * Real.exp 1 - 1)⁻¹ ∧
    0 < cohortSurvival 2 1 0 1 1 := by
  obtain ⟨_, _, _, _, _, hage, _, hγ, _⟩ :=
    gammaGompertzMakeham_marginalHazard 2 1 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, (hage 1 (by norm_num)).2.2.1⟩
  have h := (hγ (by norm_num)).1 1 (by norm_num)
  have he : 0 ≤ 2 * Real.exp 1 - 1 := by
    have h1 := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have heq : (1 : ℝ) + (2 * 1 / 1) * (Real.exp (1 * 1) - 1) =
      2 * Real.exp 1 - 1 := by
    norm_num
    ring
  rw [heq] at h
  simpa [Real.rpow_neg he, Real.rpow_one] using h

example (x : ℝ) (hx : 0 ≤ x) :
    marginalHazard 2 3 (1 / 4) 0 x = 2 * Real.exp (3 * x) + 1 / 4 ∧
    Tendsto (marginalHazard 2 3 (1 / 4) 0) atTop atTop ∧
    variance id (frailtyMeasure 0) = 0 := by
  obtain ⟨_, _, _, _, hvar, _, _, _, hzero⟩ :=
    gammaGompertzMakeham_marginalHazard 2 3 (1 / 4) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(hzero rfl).1 x hx, (hzero rfl).2, hvar⟩

end DomainsTest.Biology.GammaGompertzMakeham
