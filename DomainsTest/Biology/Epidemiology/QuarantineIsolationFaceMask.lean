/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.QuarantineIsolationFaceMask
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the quarantine–isolation model with face-mask use

On a non-degenerate admissible parameter set with `S_u(0) = 1000`, the tests instantiate
`diseaseFree_isSolution` and derive consequences of both conjuncts: the vanishing of all
nine field components at the disease-free state, and the positivity of the mixing population
together with all nine differential equations along the constant solution.

Source: C. N. Ngonghala, E. Iboi, S. Eikenberry, M. Scotch, C. R. MacIntyre, M. H. Bonds and
A. B. Gumel, "Mathematical assessment of the impact of non-pharmaceutical interventions on
curtailing the 2019 novel Coronavirus", Mathematical Biosciences 325 (2020), 108364,
Section 2, Eq. (2.1) and the force of infection, https://doi.org/10.1016/j.mbs.2020.108364.
-/

@[expose] public section

namespace DomainsTest.Biology.QuarantineIsolationFaceMask

open WantedExt.Biology.QuarantineIsolationFaceMaskWanted

/-- A non-degenerate admissible parameter set: every fraction lies strictly inside its
bounds, every rate is positive, and `f_1 + f_2 = 0.7 < 1`. -/
private def testParams : Params where
  β := 0.5
  cM := 0.6
  εM := 0.7
  ηa := 0.4
  ηh := 0.3
  θq := 0.9
  p := 0.8
  q := 0.5
  r := 0.6
  f1 := 0.3
  f2 := 0.4
  θj := 0.2
  ψq := 0.15
  σu := 0.25
  σq := 0.2
  αu := 0.1
  φu := 0.12
  σa := 0.08
  νh := 0.05
  γu := 0.1
  γh := 0.07
  γa := 0.09
  γicu := 0.06
  δu := 0.01
  δh := 0.02
  δa := 0.005
  δicu := 0.03

/-- `testParams` satisfies every admissibility bound. -/
private theorem testParams_admissible : testParams.Admissible :=
  { maskCoverage := by
      simp only [testParams, Set.mem_Ioc]
      norm_num
    maskEfficacy := by
      simp only [testParams, Set.mem_Ioc]
      norm_num
    asymptomaticInfectiousness := by
      simp only [testParams, Set.mem_Ioo]
      norm_num
    isolatedInfectiousness := by
      simp only [testParams, Set.mem_Ioo]
      norm_num
    quarantineEfficacy := by
      simp only [testParams, Set.mem_Ioc]
      norm_num
    infectionProbability := by
      simp only [testParams, Set.mem_Ioc]
      norm_num
    infectedTracedFraction := by
      simp only [testParams, Set.mem_Icc]
      norm_num
    isolatedProgressionFraction := by
      simp only [testParams, Set.mem_Icc]
      norm_num
    symptomaticFraction := by
      simp only [testParams, Set.mem_Icc]
      norm_num
    hospitalizedFraction := by
      simp only [testParams, Set.mem_Icc]
      norm_num
    progressionFractions := by
      simp only [testParams]
      norm_num
    residualSusceptibility := by
      simp only [testParams, Set.mem_Icc]
      norm_num
    rates := by
      intro v hv
      simp only [testParams] at hv
      fin_cases hv <;> norm_num }

/-- The disease-free equilibrium on the test instance: all nine rates vanish there. -/
private theorem test_field_vanishes :
    field testParams (diseaseFree 1000) = diseaseFree 0 :=
  (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).1

example : (field testParams (diseaseFree 1000)).Su = 0 :=
  congrArg State.Su test_field_vanishes

example : (field testParams (diseaseFree 1000)).Iicu = 0 :=
  congrArg State.Iicu test_field_vanishes

example : (field testParams (diseaseFree 1000)).Sq = 0 :=
  congrArg State.Sq test_field_vanishes

example : (field testParams (diseaseFree 1000)).Eu = 0 :=
  congrArg State.Eu test_field_vanishes

example : (field testParams (diseaseFree 1000)).Eq = 0 :=
  congrArg State.Eq test_field_vanishes

example : (field testParams (diseaseFree 1000)).Iu = 0 :=
  congrArg State.Iu test_field_vanishes

example : (field testParams (diseaseFree 1000)).Ia = 0 :=
  congrArg State.Ia test_field_vanishes

example : (field testParams (diseaseFree 1000)).Ih = 0 :=
  congrArg State.Ih test_field_vanishes

example : (field testParams (diseaseFree 1000)).R = 0 :=
  congrArg State.R test_field_vanishes

example : 0 < mixingPopulation testParams (diseaseFree 1000) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.mixing_pos 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Su)
    (field testParams (diseaseFree 1000)).Su (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.susceptible_u 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Sq)
    (field testParams (diseaseFree 1000)).Sq (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.susceptible_q 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Eu)
    (field testParams (diseaseFree 1000)).Eu (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.exposed_u 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Eq)
    (field testParams (diseaseFree 1000)).Eq (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.exposed_q 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Iu)
    (field testParams (diseaseFree 1000)).Iu (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.infectious_u 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Ia)
    (field testParams (diseaseFree 1000)).Ia (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.infectious_a 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Ih)
    (field testParams (diseaseFree 1000)).Ih (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.infectious_h 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).Iicu)
    (field testParams (diseaseFree 1000)).Iicu (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.intensiveCare 5 (by norm_num)

example : HasDerivWithinAt (fun _ : ℝ => (diseaseFree (1000 : ℝ)).R)
    (field testParams (diseaseFree 1000)).R (Set.Ici 0) (5 : ℝ) := by
  have h := (diseaseFree_isSolution testParams testParams_admissible 1000 (by norm_num)).2
  exact h.recovered 5 (by norm_num)

end DomainsTest.Biology.QuarantineIsolationFaceMask
