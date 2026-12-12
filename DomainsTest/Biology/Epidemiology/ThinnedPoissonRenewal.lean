/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ThinnedPoissonRenewal

/-!
# Numerical regressions for the thinned Poisson renewal likelihood

Two-day corollaries exercising every conclusion on non-degenerate data. A general serial
interval checks the maximizer at zero and at five, the estimator value `5 / 2` and
likelihood nonnegativity. A generation-grouped serial interval checks the branching-process
reduction and its value `5 / 3`. Exact proportional reporting with fraction one half checks
corrected counts and floors on days zero and two, exposure agreement and positivity, the
nonnegative corrected estimator and its value `5 / 3`, likelihood agreement and the
reported maximizer.

Source: Laura F. White and Marcello Pagano, "Reporting errors in infectious disease outbreaks,
with an application to Pandemic Influenza A/H1N1", Epidemiologic Perspectives & Innovations
7:12 (2010), Methods, equations (1)–(3) and "Estimation of R₀",
https://doi.org/10.1186/1742-5573-7-12.
-/

namespace DomainsTest.Biology.ThinnedPoissonRenewal

open scoped BigOperators NNReal
open WantedExt.Biology.ThinnedPoissonRenewalWanted

private noncomputable def serialGeneral (j : ℕ) : ℝ≥0 :=
  if j = 1 ∨ j = 2 then 1 / 2 else 0

private def casesGeneral (t : ℕ) : ℕ := 2 * t + 2

private noncomputable def RhatG : ℝ≥0 :=
  (∑ t ∈ Finset.Icc 1 2, (casesGeneral t : ℝ≥0)) /
    (∑ t ∈ Finset.Icc 1 2, renewalExposure 2 serialGeneral casesGeneral t)

private def serialBranching (_ : ℕ) : ℝ≥0 := 1

private def casesBranching (t : ℕ) : ℕ := t + 1

private noncomputable def RhatB : ℝ≥0 :=
  (∑ t ∈ Finset.Icc 1 2, (casesBranching t : ℝ≥0)) /
    (∑ t ∈ Finset.Icc 1 2, renewalExposure 1 serialBranching casesBranching t)

private noncomputable def reportFraction (_ : ℕ) : ℝ := 1 / 2

private noncomputable def casesObserved (t : ℕ) : ℝ := ((t + 1 : ℕ) : ℝ) / 2

private noncomputable def RtildeB : ℝ :=
  (∑ t ∈ Finset.Icc 1 2, casesObserved t / reportFraction t) /
    (∑ t ∈ Finset.Icc 1 2, reportedExposure 1 serialBranching casesObserved reportFraction t)

private theorem hIcc12 : Finset.Icc 1 (2 : ℕ) = ({1, 2} : Finset ℕ) := by decide

private theorem sg1 : serialGeneral 1 = 1 / 2 := by simp [serialGeneral]

private theorem sg2 : serialGeneral 2 = 1 / 2 := by simp [serialGeneral]

private theorem cg0 : casesGeneral 0 = 2 := rfl

private theorem cg1 : casesGeneral 1 = 4 := rfl

private theorem cg2 : casesGeneral 2 = 6 := rfl

private theorem hpG : ∑ j ∈ Finset.Icc 1 2, serialGeneral j = 1 := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, sg1, sg2]
  norm_num

private theorem expG1 : renewalExposure 2 serialGeneral casesGeneral 1 = 1 := by
  have hmin : min 2 1 = 1 := by decide
  have hsub : (1 : ℕ) - 1 = 0 := by decide
  simp only [renewalExposure, hmin, Finset.Icc_self, Finset.sum_singleton]
  rw [sg1, hsub, cg0]
  norm_num

private theorem expG2 : renewalExposure 2 serialGeneral casesGeneral 2 = 3 := by
  have hmin : min 2 2 = 2 := by decide
  have s1 : (2 : ℕ) - 1 = 1 := by decide
  have s2 : (2 : ℕ) - 2 = 0 := by decide
  simp only [renewalExposure, hmin]
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, sg1, sg2, s1, s2, cg1, cg0]
  norm_num

private theorem hExpG :
    0 < ∑ t ∈ Finset.Icc 1 2, renewalExposure 2 serialGeneral casesGeneral t := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, expG1, expG2]
  norm_num

private theorem ntotG : (∑ t ∈ Finset.Icc 1 2, (casesGeneral t : ℝ≥0)) = 10 := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, cg1, cg2]
  norm_num

private theorem stotG :
    (∑ t ∈ Finset.Icc 1 2, renewalExposure 2 serialGeneral casesGeneral t) = 4 := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, expG1, expG2]
  norm_num

private theorem rhatG_eq : (RhatG : ℝ) = 5 / 2 := by
  simp only [RhatG]
  rw [ntotG, stotG]
  norm_num [NNReal.coe_div]

private theorem hpB : ∑ j ∈ Finset.Icc 1 1, serialBranching j = 1 := by
  rw [Finset.Icc_self, Finset.sum_singleton]
  rfl

private theorem hp1B : serialBranching 1 = 1 := rfl

private theorem cb0 : casesBranching 0 = 1 := rfl

private theorem cb1 : casesBranching 1 = 2 := rfl

private theorem cb2 : casesBranching 2 = 3 := rfl

private theorem expB1 : renewalExposure 1 serialBranching casesBranching 1 = 1 := by
  have hmin : min 1 1 = 1 := by decide
  have hsub : (1 : ℕ) - 1 = 0 := by decide
  simp only [renewalExposure, hmin, Finset.Icc_self, Finset.sum_singleton, serialBranching,
    hsub, cb0]
  norm_num

private theorem expB2 : renewalExposure 1 serialBranching casesBranching 2 = 2 := by
  have hmin : min 1 2 = 1 := by decide
  have hsub : (2 : ℕ) - 1 = 1 := by decide
  simp only [renewalExposure, hmin, Finset.Icc_self, Finset.sum_singleton, serialBranching,
    hsub, cb1]
  norm_num

private theorem hExpB :
    0 < ∑ t ∈ Finset.Icc 1 2, renewalExposure 1 serialBranching casesBranching t := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, expB1, expB2]
  norm_num

private theorem ntotB : (∑ t ∈ Finset.Icc 1 2, (casesBranching t : ℝ≥0)) = 5 := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, cb1, cb2]
  norm_num

private theorem stotB :
    (∑ t ∈ Finset.Icc 1 2, renewalExposure 1 serialBranching casesBranching t) = 3 := by
  rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, expB1, expB2]
  norm_num

private theorem rhatB_eq : (RhatB : ℝ) = 5 / 3 := by
  simp only [RhatB]
  rw [ntotB, stotB]
  norm_num [NNReal.coe_div]

private theorem branchRHS :
    (∑ t ∈ Finset.Icc 1 2, ((casesBranching t : ℕ) : ℝ)) /
      (∑ t ∈ Finset.Icc 1 2, ((casesBranching (t - 1) : ℕ) : ℝ)) = 5 / 3 := by
  have e1 : (∑ t ∈ Finset.Icc 1 2, ((casesBranching t : ℕ) : ℝ)) = 5 := by
    rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, cb1, cb2]
    norm_num
  have e2 : (∑ t ∈ Finset.Icc 1 2, ((casesBranching (t - 1) : ℕ) : ℝ)) = 3 := by
    have s1 : (1 : ℕ) - 1 = 0 := by decide
    have s2 : (2 : ℕ) - 1 = 1 := by decide
    rw [hIcc12, Finset.sum_insert (by decide), Finset.sum_singleton, s1, s2, cb0, cb1]
    norm_num
  rw [e1, e2]

private theorem hqB : ∀ t ≤ 2, 0 < reportFraction t := by
  intro t _
  simp only [reportFraction]
  norm_num

private theorem hMB :
    ∀ t ≤ 2, casesObserved t = reportFraction t * ((casesBranching t : ℕ) : ℝ) := by
  intro t _
  simp only [casesObserved, reportFraction, casesBranching]
  ring

example : (RhatG : ℝ) = 5 / 2 ∧
    renewalLikelihood 2 2 serialGeneral casesGeneral 0 ≤
      renewalLikelihood 2 2 serialGeneral casesGeneral RhatG ∧
    renewalLikelihood 2 2 serialGeneral casesGeneral 5 ≤
      renewalLikelihood 2 2 serialGeneral casesGeneral RhatG := by
  have h := renewalLikelihood_max_reporting 2 2 serialGeneral casesGeneral hpG hExpG
  exact ⟨rhatG_eq, h.2.1 0, h.2.1 5⟩

example (R : ℝ≥0) : 0 ≤ renewalLikelihood 2 2 serialGeneral casesGeneral R := by
  have h := (renewalLikelihood_max_reporting 2 2 serialGeneral casesGeneral hpG hExpG).1 R
  rw [h]
  apply Finset.prod_nonneg
  intro t _
  exact div_nonneg (mul_nonneg (Real.exp_nonneg _)
    (pow_nonneg (by positivity) _)) (by positivity)

example : (RhatB : ℝ) =
      (∑ t ∈ Finset.Icc 1 2, ((casesBranching t : ℕ) : ℝ)) /
        (∑ t ∈ Finset.Icc 1 2, ((casesBranching (t - 1) : ℕ) : ℝ)) ∧
    (RhatB : ℝ) = 5 / 3 ∧
    (∑ t ∈ Finset.Icc 1 2, ((casesBranching t : ℕ) : ℝ)) /
      (∑ t ∈ Finset.Icc 1 2, ((casesBranching (t - 1) : ℕ) : ℝ)) = 5 / 3 := by
  have h := renewalLikelihood_max_reporting 2 1 serialBranching casesBranching hpB hExpB
  exact ⟨h.2.2.1 hp1B, rhatB_eq, branchRHS⟩

example : (casesObserved 0 / reportFraction 0 = ((casesBranching 0 : ℕ) : ℝ) ∧
      ⌊casesObserved 0 / reportFraction 0⌋₊ = casesBranching 0) ∧
    (casesObserved 2 / reportFraction 2 = ((casesBranching 2 : ℕ) : ℝ) ∧
      ⌊casesObserved 2 / reportFraction 2⌋₊ = casesBranching 2) ∧
    reportedExposure 1 serialBranching casesObserved reportFraction 1 =
      ((renewalExposure 1 serialBranching casesBranching 1 : ℝ≥0) : ℝ) ∧
    0 < (∑ t ∈ Finset.Icc 1 2,
      reportedExposure 1 serialBranching casesObserved reportFraction t) ∧
    0 ≤ RtildeB ∧ (RtildeB : ℝ) = 5 / 3 ∧
    reportedLikelihood 2 1 serialBranching casesObserved reportFraction 1 =
      renewalLikelihood 2 1 serialBranching casesBranching 1 ∧
    reportedLikelihood 2 1 serialBranching casesObserved reportFraction 0 ≤
      reportedLikelihood 2 1 serialBranching casesObserved reportFraction RtildeB := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
    (renewalLikelihood_max_reporting 2 1 serialBranching casesBranching hpB hExpB).2.2.2
      casesObserved reportFraction hqB hMB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact c1 0 (Nat.zero_le _)
  · exact c1 2 le_rfl
  · exact c2 1 (by decide)
  · exact c3
  · exact c4
  · simp only [RtildeB]
    rw [c5]
    exact rhatB_eq
  · simpa using c6 1
  · simp only [RtildeB]
    simpa using c7 0

end DomainsTest.Biology.ThinnedPoissonRenewal
