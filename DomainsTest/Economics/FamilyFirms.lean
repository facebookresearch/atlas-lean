/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FamilyFirms
import Mathlib.Tactic.NormNum

/-!
# Tests for founder management and monitoring

Concrete applications of
`MathlibExt.Economics.FamilyFirmsWanted.founderManagement_payoffs_and_monitoring`
cover revenue conservation, legal protection, family welfare, manager participation,
professional welfare, concavity, and monitoring below and above the cap. Interior and
binding-cap examples verify optimality against every feasible monitoring level and strict
improvement over distinct feasible choices. A negative-revenue example checks that the
unconditional concavity conclusion does not require positive revenue.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Section I, pp. 6–10 (timing, Assumption 1, diversion and monitoring), and Section
II.A–B, pp. 12–16 (welfare, participation, monitoring choice and Assumption 2).
-/

@[expose] public section

namespace DomainsTest.Economics.FamilyFirms

open MathlibExt.Economics.FamilyFirmsWanted

example : (1 / 8 : ℝ) * 2 + (1 - 1 / 8) * 2 = 2 ∧
    1 - (3 / 4 : ℝ) ≤ 1 - 1 / 8 ∧
    familyPayoff (1 / 2) 1 (1 / 8) = 9 / 16 ∧
    familyWelfare (1 / 2) 1 3 (1 / 8) = 4 := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) 1 2 3 (1 / 2) 4
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hfamily := h.2.2.1 (1 / 8) (by norm_num)
  have hpayoff := hfamily.1
  have hwelfare := hfamily.2.2
  norm_num at hpayoff hwelfare
  refine ⟨h.1 2 (1 / 8), h.2.1 (1 / 8) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num), ?_, ?_⟩
  · exact hpayoff
  · exact hwelfare

example : managerPayoff 2 (1 / 2) (1 / 2) (1 / 4) = 3 / 2 ∧
    managerParticipates 2 (1 / 2) (1 / 2) (1 / 2) (1 / 4) ∧
    professionalWelfare 2 4 (1 / 2) (1 / 2) (1 / 4) = 3 / 8 ∧
    cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (1 / 4) =
      monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (1 / 4) ∧
    cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (3 / 4) = -5 / 8 ∧
    ¬ managerParticipates 2 (1 / 2) (-1) (1 / 2) (1 / 4) := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) 1 2 3 (1 / 2) 4
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hm := h.2.2.2.1 (1 / 2) (by norm_num) (1 / 4) (by norm_num) (by norm_num) (by norm_num)
  have hp := h.2.2.2.2.1 (1 / 4) (by norm_num)
  have haccept := (hp.1 (by norm_num)).mpr (by norm_num)
  have hwelfare := hp.2.1 haccept
  have habove := h.2.2.2.2.2.1 (3 / 4) (by norm_num)
  have hnegative := founderManagement_payoffs_and_monitoring (1 / 2) 1 2 3 (1 / 2) 4
    (-1) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hreject := (hnegative.2.2.2.2.1 (1 / 4) (by norm_num)).1 (by norm_num)
  norm_num at hm hwelfare habove
  refine ⟨hm, haccept, hwelfare, hp.2.2, ?_, ?_⟩
  · simpa only [neg_div] using habove
  · rw [hreject]
    norm_num

example : ConcaveOn ℝ Set.univ (monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2)) ∧
    IsMaxOn (monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2)) Set.univ (1 / 4) ∧
    (1 / 4 : ℝ) ∈ Set.Icc 0 (1 / 2) ∧
    (1 / 4 : ℝ) ∈ Set.Icc 0 1 ∧
    IsMaxOn (monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2))
      (Set.Icc 0 (1 / 2)) (1 / 4) ∧
    IsMaxOn (cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2))
      (Set.Icc 0 1) (1 / 4) ∧
    monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (1 / 8) <
      monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (1 / 4) ∧
    cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (3 / 4) <
      cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 2) (1 / 4) := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) 1 2 3 (1 / 2) 4
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hopt := h.2.2.2.2.2.2.2 (by norm_num)
  have ht : (1 / 2 : ℝ) * 2 / 4 = 1 / 4 := by norm_num
  rw [ht, min_eq_right (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hopt
  exact ⟨h.2.2.2.2.2.2.1, hopt.2.1, hopt.2.2.1, hopt.2.2.2.1,
    hopt.2.2.2.2.1, hopt.2.2.2.2.2, by norm_num [monitoringPayoff],
    by norm_num [cappedMonitoringPayoff]⟩

example : (1 / 8 : ℝ) ∈ Set.Icc 0 (1 / 8) ∧
    (1 / 8 : ℝ) ∈ Set.Icc 0 1 ∧
    IsMaxOn (monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8))
      (Set.Icc 0 (1 / 8)) (1 / 8) ∧
    IsMaxOn (cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8))
      (Set.Icc 0 1) (1 / 8) ∧
    monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8) (1 / 16) <
      monitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8) (1 / 8) ∧
    cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8) (1 / 4) <
      cappedMonitoringPayoff (1 / 2) 2 4 (1 / 2) (1 / 8) (1 / 8) := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) 1 2 3 (1 / 2) 4
    (1 / 2) (1 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hopt := h.2.2.2.2.2.2.2 (by norm_num)
  have ht : (1 / 2 : ℝ) * 2 / 4 = 1 / 4 := by norm_num
  rw [ht, min_eq_left (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4)] at hopt
  exact ⟨hopt.2.2.1, hopt.2.2.2.1, hopt.2.2.2.2.1, hopt.2.2.2.2.2,
    by norm_num [monitoringPayoff], by norm_num [cappedMonitoringPayoff]⟩

example : ConcaveOn ℝ Set.univ (monitoringPayoff (1 / 2) (-2) 4 (1 / 2) (1 / 2)) := by
  have h := founderManagement_payoffs_and_monitoring (1 / 2) (-3) (-2) 3 0 4
    (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact h.2.2.2.2.2.2.1

end DomainsTest.Economics.FamilyFirms
