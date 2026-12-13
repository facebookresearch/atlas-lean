/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FamilyFirmsSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tests for the separation of ownership and management

* Claim 1 with `vF = 1`, `B = 2`, `vM = 3`, `c = 1` and `k = 10`, where `vM - c = 2 < 3 = vF + B`:
  at `φbar = 1/2`, the arrangement with no retained stake, no wage and no monitoring, which the
  manager accepts, gives the founder less than family management.
* Claim 2 with `vF = 0`, `B = 1/10`, `vM = 2`, `c = 0` and `k = 4`, where
  `vF + B = 1/10 < 1/2 = vM ^ 2 / (2 * k)`: even under no legal protection, `φbar = 1`, some
  accepted arrangement beats family management.
* The weak inequality of the source does not give strict separation: with `vF = B = 1/4`, `vM = 2`,
  `c = 0` and `k = 4`, `vF + B = vM ^ 2 / (2 * k)`, and at `φbar = 1` no accepted arrangement beats
  family management.
* Claim 2 needs positive professional revenues: with `vM = -1`, `c = 0`, `vF = -2`, `B = 12/5`
  and `k = 1`, which satisfy `0 ≤ c`, the model's two assumptions and `vF + B < vM ^ 2 / (2 * k)`,
  no arrangement under a professional manager is accepted at `φbar = 1`.
* Claim 2 needs a nonnegative outside utility: with `vM = 2`, `c = -10`, `vF = 0`, `B = 9/5` and
  `k = 1`, which satisfy `0 < vM`, the model's two assumptions and `vF + B < vM ^ 2 / (2 * k)`,
  every arrangement under a professional manager at `φbar = 1` gives less than family management.
-/

open MathlibExt.Economics.FamilyFirmsWanted MathlibExt.Economics.ProfessionalManagerWanted
open Domains.Economics.FamilyFirms

namespace DomainsTest.Economics.FamilyFirmsSeparation

/-- Claim 1: the accepted arrangement with no stake, no wage and no monitoring gives less than
family management. -/
example : professionalWelfare 3 10 0 (1 / 2) 0 < familyWelfare (1 / 2) 1 2 (1 / 2) := by
  refine (ownership_management_separation 1 3 2 1 10 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩ 0
    ⟨le_rfl, zero_le_one⟩ 0 (Set.mem_Ici.mpr le_rfl) 0 ⟨le_rfl, by norm_num⟩ ?_ ?_ (1 / 2)
    ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, le_rfl⟩
  · unfold managerParticipates managerPayoff
    norm_num
  · norm_num

/-- Claim 2 under no legal protection: some accepted arrangement beats family management. -/
example : ∃ w m : ℝ, managerParticipates 2 0 w 1 m ∧
    familyWelfare (1 / 2) 0 (1 / 10) 1 < professionalWelfare 2 4 w 1 m := by
  obtain ⟨_, -, w, -, m, -, hpart, -, -, hbeat⟩ :=
    (ownership_management_separation 0 2 (1 / 10) 0 4 (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)).2 (by norm_num) 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨w, m, hpart, hbeat (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩⟩

/-- At the source's weak inequality `vF + B = vM ^ 2 / (2 * k)`, no accepted arrangement beats
family management under no legal protection. -/
example (α α' φ w m : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Ici (0 : ℝ))
    (hm : m ∈ Set.Icc (0 : ℝ) 1) (hpart : managerParticipates 2 0 w 1 m)
    (hcons : m = min 1 (α * 2 / 4)) :
    professionalWelfare 2 4 w 1 m ≤ familyWelfare α' (1 / 4) (1 / 4) φ := by
  obtain ⟨-, -, h3⟩ := professionalManager_stake_wage_and_monitoring 2 0 4 1 (by norm_num) le_rfl
    (by norm_num) ⟨zero_le_one, le_rfl⟩ (by norm_num)
  obtain ⟨-, -, -, -, hopt, -⟩ := h3 (by norm_num)
  have h := hopt α hα w hw m hm hpart hcons
  have hfam : familyWelfare α' (1 / 4) (1 / 4) φ = 1 / 2 := by
    unfold familyWelfare familyPayoff
    ring
  rw [hfam]
  norm_num at h
  exact h

/-- Claim 2 needs positive professional revenues: `vM = -1`, `c = 0`, `vF = -2`, `B = 12/5` and
`k = 1` satisfy `0 ≤ c`, the model's two assumptions and `vF + B < vM ^ 2 / (2 * k)`, yet under no
legal protection the manager accepts no arrangement. -/
example : (0 : ℝ) ≤ 0 ∧ (-2 : ℝ) < -1 - 0 ∧ (-1 : ℝ) / 1 + 0 / -1 < 1 ∧
    (-2 : ℝ) + 12 / 5 < (-1) ^ 2 / (2 * 1) ∧
    ¬ ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Ici (0 : ℝ), ∃ m ∈ Set.Icc (0 : ℝ) 1,
      managerParticipates (-1) 0 w 1 m ∧ m = min 1 (α * -1 / 1) := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨α, hα, w, hw, m, -, hpart, hcons⟩
  unfold managerParticipates managerPayoff at hpart
  have hmα : m ≤ α * -1 / 1 := by
    rw [hcons]
    exact min_le_right _ _
  have hw' : (0 : ℝ) ≤ w := hw
  linarith [hα.1]

/-- Claim 2 needs a nonnegative outside utility: `vM = 2`, `c = -10`, `vF = 0`, `B = 9/5` and
`k = 1` satisfy `0 < vM`, the model's two assumptions and `vF + B < vM ^ 2 / (2 * k)`, yet under no
legal protection every arrangement under a professional manager gives less than family
management. -/
example : (0 : ℝ) < 2 ∧ (0 : ℝ) < 2 - -10 ∧ (2 : ℝ) / 1 + -10 / 2 < 1 ∧
    (0 : ℝ) + 9 / 5 < 2 ^ 2 / (2 * 1) ∧
    ∀ α' φ w m : ℝ, w ∈ Set.Ici (0 : ℝ) → m ∈ Set.Icc (0 : ℝ) 1 →
      professionalWelfare 2 1 w 1 m < familyWelfare α' 0 (9 / 5) φ := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro α' φ w m hw hm
  have hw' : (0 : ℝ) ≤ w := hw
  have hprod : 0 ≤ (1 - m) * (3 - m) :=
    mul_nonneg (sub_nonneg.mpr hm.2) (by linarith [hm.2])
  unfold professionalWelfare familyWelfare familyPayoff
  nlinarith

end DomainsTest.Economics.FamilyFirmsSeparation
