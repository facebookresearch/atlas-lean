/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Economics.FamilyFirmsWanted
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace MathlibExt.Economics.ProfessionalManagerWanted

/-- **Optimal ownership and monitoring after hiring a professional manager.**
Suppose professional-management revenue is `vM > 0`, the manager's net outside
utility is `c ≥ 0`, monitoring costs `k * m ^ 2 / 2` with `k > 0`, and the legal
diversion cap is `φbar ∈ [0, 1]` with `vM / k + c / vM < 1` (Assumption 2).
The founder hires a professional manager, choosing a retained stake `α ∈ [0, 1]`
and a wage rate `w ≥ 0`; monitoring `m ∈ [0, φbar]` is then his date-2 choice,
`m = min φbar (α * vM / k)`, and the manager accepts exactly when
`FamilyFirmsWanted.managerParticipates` holds. Then the smallest optimal
retained stake `α*`, the optimal wage rate `w*` and monitoring `m*`, and founder
welfare `V^S` (`FamilyFirmsWanted.professionalWelfare` at the optimum) depend on
`φbar` as follows.

1. If `φbar ≤ c / vM`: `α* = 0`, `w* = c / vM - φbar`, `m* = 0`, `V^S = vM - c`;
   when `φbar = 0` every `α ∈ [0, 1]` attains `V^S`.
2. If `c / vM < φbar ≤ c / vM + vM / k`:
   `α* = (k / vM) * (φbar - c / vM)`, `w* = 0`, `m* = φbar - c / vM`,
   `V^S = vM - c - (k / 2) * (φbar - c / vM) ^ 2`;
   when `c = 0` every `α ∈ [α*, 1]` attains `V^S`.
3. If `φbar > c / vM + vM / k`: `α* = 1`, `w* = 0`, `m* = vM / k`,
   `V^S = vM * (1 - φbar) + vM ^ 2 / (2 * k)`; the manager keeps the positive
   rent `(φbar - vM / k) * vM - c` (`managerPayoff` at the optimum less `c`).

In each case the statement records feasibility of the triple, participation,
the date-2 monitoring rule, the welfare value, the global welfare upper bound
over all monitoring-consistent feasible choices, least-stake optimality, and
unique-optimal wage and monitoring. The conditions `0 < k`, `φbar ∈ [0, 1]` and
`vM / k + c / vM < 1` are the source's standard setup (monitoring-cost
positivity, legal cap range, Assumption 2).

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Lemma 2 and the analysis before it in Section II.B, pp. 13–17, and the proofs of
Lemmas 2 and 3 in the appendix, pp. 49 and 51. Lemma 2 gives an optimal stake in each regime. It
does not prove the two boundary descriptions of all optimal stakes. Footnote 6 assumes that the
legal diversion cap plus the wage rate is less than one; the comparison here imposes no such upper
bound. -/
theorem_wanted professionalManager_stake_wage_and_monitoring
    (vM c k φbar : ℝ)
    (hvM : 0 < vM) (hc : 0 ≤ c) (hk : 0 < k)
    (hφbar : φbar ∈ Set.Icc (0 : ℝ) 1)
    (hparameters : vM / k + c / vM < 1) :
    (φbar ≤ c / vM →
      ((0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ c / vM - φbar ∧
        (0 : ℝ) ∈ Set.Icc (0 : ℝ) φbar ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1) ∧
      FamilyFirmsWanted.managerParticipates vM c (c / vM - φbar) φbar 0 ∧
      (0 : ℝ) = min φbar (0 * vM / k) ∧
      FamilyFirmsWanted.professionalWelfare vM k (c / vM - φbar) φbar 0 =
        vM - c ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m ≤ vM - c) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m = vM - c →
        (0 : ℝ) ≤ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m = vM - c →
        w = c / vM - φbar ∧ m = (0 : ℝ)) ∧
      (φbar = 0 → ∀ α ∈ Set.Icc (0 : ℝ) 1,
        FamilyFirmsWanted.managerParticipates vM c (c / vM - φbar) φbar
          (min φbar (α * vM / k)) ∧
        FamilyFirmsWanted.professionalWelfare vM k (c / vM - φbar) φbar
          (min φbar (α * vM / k)) = vM - c)) ∧
    (c / vM < φbar → φbar ≤ c / vM + vM / k →
      (k / vM * (φbar - c / vM) ∈ Set.Icc (0 : ℝ) 1 ∧
        φbar - c / vM ∈ Set.Icc (0 : ℝ) φbar ∧
        φbar - c / vM ∈ Set.Icc (0 : ℝ) 1) ∧
      FamilyFirmsWanted.managerParticipates vM c 0 φbar (φbar - c / vM) ∧
      φbar - c / vM = min φbar (k / vM * (φbar - c / vM) * vM / k) ∧
      FamilyFirmsWanted.professionalWelfare vM k 0 φbar (φbar - c / vM) =
        vM - c - k / 2 * (φbar - c / vM) ^ 2 ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m ≤
          vM - c - k / 2 * (φbar - c / vM) ^ 2) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m =
          vM - c - k / 2 * (φbar - c / vM) ^ 2 →
        k / vM * (φbar - c / vM) ≤ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m =
          vM - c - k / 2 * (φbar - c / vM) ^ 2 →
        w = (0 : ℝ) ∧ m = φbar - c / vM) ∧
      (c = 0 → ∀ α ∈ Set.Icc (k / vM * (φbar - c / vM)) 1,
        FamilyFirmsWanted.managerParticipates vM c 0 φbar
          (min φbar (α * vM / k)) ∧
        FamilyFirmsWanted.professionalWelfare vM k 0 φbar
          (min φbar (α * vM / k)) =
          vM - c - k / 2 * (φbar - c / vM) ^ 2)) ∧
    (c / vM + vM / k < φbar →
      ((1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        vM / k ∈ Set.Icc (0 : ℝ) φbar ∧ vM / k ∈ Set.Icc (0 : ℝ) 1) ∧
      FamilyFirmsWanted.managerParticipates vM c 0 φbar (vM / k) ∧
      vM / k = min φbar (1 * vM / k) ∧
      FamilyFirmsWanted.professionalWelfare vM k 0 φbar (vM / k) =
        vM * (1 - φbar) + vM ^ 2 / (2 * k) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m ≤
          vM * (1 - φbar) + vM ^ 2 / (2 * k)) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m =
          vM * (1 - φbar) + vM ^ 2 / (2 * k) → (1 : ℝ) ≤ α) ∧
      (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar,
        FamilyFirmsWanted.managerParticipates vM c w φbar m →
        m = min φbar (α * vM / k) →
        FamilyFirmsWanted.professionalWelfare vM k w φbar m =
          vM * (1 - φbar) + vM ^ 2 / (2 * k) →
        w = (0 : ℝ) ∧ m = vM / k) ∧
      FamilyFirmsWanted.managerPayoff vM 0 φbar (vM / k) - c =
        (φbar - vM / k) * vM - c ∧
      0 < (φbar - vM / k) * vM - c)

end MathlibExt.Economics.ProfessionalManagerWanted
