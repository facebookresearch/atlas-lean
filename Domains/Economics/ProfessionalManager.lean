/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Ownership and monitoring under professional management

The professional-management definitions `FamilyFirmsWanted.managerPayoff`,
`managerParticipates`, and `professionalWelfare` live in this `Domains` module.
For `vM > 0`, `c ≥ 0`, `k > 0`, `φbar ∈ [0, 1]`, and `vM / k + c / vM < 1`,
the optimal ownership theorem proves feasibility, participation, monitoring consistency,
optimal welfare, least retained stake, and unique wage and monitoring in each of the three
legal-cap regimes, together with the zero-cap and zero-outside-utility special cases.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance
58(5):2167–2201 (2003), doi:10.1111/1540-6261.00601. Locators refer to the authors'
accepted manuscript, LSE Research Online eprint 69549, http://eprints.lse.ac.uk/69549/:
Lemma 2 and the analysis before it in Section II.B, pp. 13–17, and the proofs of
Lemmas 2 and 3 in the appendix, pp. 49 and 51. Lemma 2 gives an optimal stake in each regime. It
does not prove the two boundary descriptions of all optimal stakes. Footnote 6 assumes that the
legal diversion cap plus the wage rate is less than one; the comparison here imposes no such upper
bound.
-/

@[expose] public section

namespace MathlibExt.Economics.FamilyFirmsWanted

/-- The professional manager's wage plus his diversion net of monitoring,
$w v_M + (\varphi - m) v_M$, for diversion `φ` and monitoring `m` as fractions of revenue `vM`. The
private-benefit term is not floored at zero, unlike the source, where the manager has "discretion
over $\max\{0, (\bar\phi - m)v_M\}$ in resources" (Burkart, Panunzi and Shleifer 2003, §II.B,
p. 14 of the LSE author copy); the two agree when $(\varphi - m) v_M \ge 0$, as in the model, where
monitoring never exceeds the legal cap and the manager diverts at the cap. -/
def managerPayoff (vM w φ m : ℝ) : ℝ :=
  w * vM + (φ - m) * vM

/-- Date-1 acceptance at the legal diversion cap, for outside utility `c`. As in the source, written
for monitoring at most the cap. -/
def managerParticipates (vM c w φbar m : ℝ) : Prop :=
  c ≤ managerPayoff vM w φbar m

/-- The founder's welfare under professional management at diversion cap `φbar`: shareholders'
revenue $(1 - w - \bar\varphi + m)v_M$ (retained dividends plus fair sale proceeds) less the
monitoring cost $k m^2 / 2$. The formula is the source's for $m \le \bar\varphi$; monitoring beyond
the cap has no effect in the source (compare `cappedMonitoringPayoff`). -/
noncomputable def professionalWelfare (vM k w φbar m : ℝ) : ℝ :=
  (1 - w - φbar + m) * vM - k * m ^ 2 / 2


end MathlibExt.Economics.FamilyFirmsWanted

namespace MathlibExt.Economics.ProfessionalManagerWanted

open FamilyFirmsWanted

private theorem first_bound (v c k w p m : ℝ) (hk : 0 < k)
    (hp : managerParticipates v c w p m) :
    professionalWelfare v k w p m ≤ v - c := by
  have hcost := mul_nonneg hk.le (sq_nonneg m)
  unfold managerParticipates managerPayoff at hp
  unfold professionalWelfare
  nlinarith

private theorem first_unique (v c k w p m : ℝ) (hv : 0 < v) (hk : 0 < k)
    (hp : managerParticipates v c w p m)
    (he : professionalWelfare v k w p m = v - c) :
    w = c / v - p ∧ m = 0 := by
  have ht : c / v * v = c := div_mul_cancel₀ c (ne_of_gt hv)
  have hcost := mul_nonneg hk.le (sq_nonneg m)
  unfold managerParticipates managerPayoff at hp
  unfold professionalWelfare at he
  have hzero : k * m ^ 2 = 0 := by nlinarith
  have hm : m = 0 := by
    have hs : m ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hk)
    nlinarith [sq_nonneg m]
  refine ⟨?_, hm⟩
  rw [hm] at he
  nlinarith

private theorem second_bound_unique (v c k p w m : ℝ)
    (hv : 0 < v) (hk : 0 < k) (hd : 0 < p - c / v)
    (hdk : k * (p - c / v) ≤ v) (hw : 0 ≤ w) (hm : 0 ≤ m)
    (hp : managerParticipates v c w p m) :
    professionalWelfare v k w p m ≤ v - c - k / 2 * (p - c / v) ^ 2 ∧
    (professionalWelfare v k w p m = v - c - k / 2 * (p - c / v) ^ 2 →
      w = 0 ∧ m = p - c / v) := by
  set d := p - c / v with hde
  have ht : c / v * v = c := div_mul_cancel₀ c (ne_of_gt hv)
  have hwv := mul_nonneg hw hv.le
  have hgap : v - c - k / 2 * d ^ 2 - professionalWelfare v k w p m =
      w * v + (d - m) * (v - k / 2 * (d + m)) := by
    unfold professionalWelfare
    dsimp [d]
    nlinarith [ht]
  obtain hlt | heq | hgt := lt_trichotomy m d
  · have hfactor : 0 < v - k / 2 * (d + m) := by
      nlinarith [mul_pos hk (sub_pos.mpr hlt)]
    have hstrict := mul_pos (sub_pos.mpr hlt) hfactor
    have hvalue : professionalWelfare v k w p m < v - c - k / 2 * d ^ 2 := by
      linarith
    exact ⟨hvalue.le, fun he => False.elim (ne_of_lt hvalue he)⟩
  · subst m
    rw [sub_self, zero_mul, add_zero] at hgap
    refine ⟨by linarith, ?_⟩
    intro he
    have hwzero : w * v = 0 := by linarith
    exact ⟨(mul_eq_zero.mp hwzero).resolve_right (ne_of_gt hv), rfl⟩
  · unfold managerParticipates managerPayoff at hp
    have hsq : 0 < m ^ 2 - d ^ 2 := by nlinarith
    have hcost := mul_pos hk hsq
    have hvalue : professionalWelfare v k w p m < v - c - k / 2 * d ^ 2 := by
      unfold professionalWelfare
      nlinarith
    exact ⟨hvalue.le, fun he => False.elim (ne_of_lt hvalue he)⟩

private theorem third_bound_unique (v k p w m : ℝ) (hv : 0 < v)
    (hk : 0 < k) (hw : 0 ≤ w) :
    professionalWelfare v k w p m ≤ v * (1 - p) + v ^ 2 / (2 * k) ∧
    (professionalWelfare v k w p m = v * (1 - p) + v ^ 2 / (2 * k) →
      w = 0 ∧ m = v / k) := by
  have hgap : v * (1 - p) + v ^ 2 / (2 * k) - professionalWelfare v k w p m =
      w * v + k / 2 * (m - v / k) ^ 2 := by
    unfold professionalWelfare
    field_simp
    ring
  have hwv := mul_nonneg hw hv.le
  have hcost := mul_nonneg (by linarith : 0 ≤ k / 2) (sq_nonneg (m - v / k))
  refine ⟨by linarith, ?_⟩
  intro he
  have hwzero : w * v = 0 := by linarith
  have hczero : k / 2 * (m - v / k) ^ 2 = 0 := by linarith
  have hs : (m - v / k) ^ 2 = 0 :=
    (mul_eq_zero.mp hczero).resolve_left (by linarith)
  exact ⟨(mul_eq_zero.mp hwzero).resolve_right (ne_of_gt hv), by nlinarith⟩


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
public theorem professionalManager_stake_wage_and_monitoring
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
    := by
  have hcv : 0 ≤ c / vM := div_nonneg hc hvM.le
  have hvk : 0 < vM / k := div_pos hvM hk
  have ht : c / vM * vM = c := div_mul_cancel₀ c (ne_of_gt hvM)
  have hq : vM / k * k = vM := div_mul_cancel₀ vM (ne_of_gt hk)
  have hmonitor : ∀ α m : ℝ, m = min φbar (α * vM / k) →
      k * m ≤ α * vM := by
    intro α m hm
    have hb : m ≤ α * vM / k := hm ▸ min_le_right φbar (α * vM / k)
    nlinarith [(le_div_iff₀ hk).mp hb]
  refine ⟨?_, ?_, ?_⟩
  · intro hlow
    have hp : FamilyFirmsWanted.managerParticipates vM c (c / vM - φbar) φbar 0 := by
      unfold FamilyFirmsWanted.managerParticipates FamilyFirmsWanted.managerPayoff
      nlinarith
    have he : FamilyFirmsWanted.professionalWelfare vM k (c / vM - φbar) φbar 0 =
        vM - c := by
      unfold FamilyFirmsWanted.professionalWelfare
      nlinarith
    refine ⟨⟨by simp, sub_nonneg.mpr hlow, ⟨le_rfl, hφbar.1⟩, by simp⟩,
      hp, ?_, he, ?_, ?_, ?_, ?_⟩
    · simp only [zero_mul, zero_div, min_eq_right hφbar.1]
    · intro α hα w hw m hm hp hmrule
      exact first_bound vM c k w φbar m hk hp
    · intro α hα w hw m hm hp hmrule he
      exact hα.1
    · intro α hα w hw m hm hp hmrule he
      exact first_unique vM c k w φbar m hvM hk hp he
    · intro hzero α hα
      have hnn : 0 ≤ α * vM / k := div_nonneg (mul_nonneg hα.1 hvM.le) hk.le
      have hm : min φbar (α * vM / k) = 0 := by rw [hzero, min_eq_left hnn]
      rw [hm]
      exact ⟨hp, he⟩
  · intro hhigh hlow
    have hd : 0 < φbar - c / vM := sub_pos.mpr hhigh
    have hdk : k * (φbar - c / vM) ≤ vM := by
      nlinarith [mul_nonneg hk.le (by linarith : 0 ≤ vM / k - (φbar - c / vM))]
    have hs : (k / vM * (φbar - c / vM)) * vM = k * (φbar - c / vM) := by
      field_simp
    have ha0 : 0 ≤ k / vM * (φbar - c / vM) :=
      mul_nonneg (div_nonneg hk.le hvM.le) hd.le
    have ha1 : k / vM * (φbar - c / vM) ≤ 1 := by nlinarith
    have hmφ : φbar - c / vM ≤ φbar := by linarith
    have hp : FamilyFirmsWanted.managerParticipates vM c 0 φbar (φbar - c / vM) := by
      unfold FamilyFirmsWanted.managerParticipates FamilyFirmsWanted.managerPayoff
      nlinarith
    have he : FamilyFirmsWanted.professionalWelfare vM k 0 φbar (φbar - c / vM) =
        vM - c - k / 2 * (φbar - c / vM) ^ 2 := by
      unfold FamilyFirmsWanted.professionalWelfare
      nlinarith
    have hcancel : k / vM * (φbar - c / vM) * vM / k = φbar - c / vM := by
      field_simp
    refine ⟨⟨⟨ha0, ha1⟩, ⟨hd.le, hmφ⟩, ⟨hd.le, hmφ.trans hφbar.2⟩⟩,
      hp, ?_, he, ?_, ?_, ?_, ?_⟩
    · rw [hcancel, min_eq_right hmφ]
    · intro α hα w hw m hm hp hmrule
      exact (second_bound_unique vM c k φbar w m hvM hk hd hdk hw hm.1 hp).1
    · intro α hα w hw m hm hp hmrule he
      have hmopt := (second_bound_unique vM c k φbar w m hvM hk hd hdk hw hm.1 hp).2 he
      have hb := hmonitor α m hmrule
      rw [hmopt.2] at hb
      nlinarith
    · intro α hα w hw m hm hp hmrule he
      exact (second_bound_unique vM c k φbar w m hvM hk hd hdk hw hm.1 hp).2 he
    · intro hc0 α hα
      have hb := mul_le_mul_of_nonneg_right hα.1 hvM.le
      rw [hs] at hb
      have hmcap : φbar ≤ α * vM / k := by
        apply (le_div_iff₀ hk).mpr
        simp only [hc0, zero_div, sub_zero] at hb
        nlinarith
      have hm : min φbar (α * vM / k) = φbar - c / vM := by
        rw [min_eq_left hmcap, hc0, zero_div, sub_zero]
      rw [hm]
      exact ⟨hp, he⟩
  · intro hhigh
    have hqφ : vM / k ≤ φbar := by linarith
    have hp : FamilyFirmsWanted.managerParticipates vM c 0 φbar (vM / k) := by
      unfold FamilyFirmsWanted.managerParticipates FamilyFirmsWanted.managerPayoff
      nlinarith [mul_pos (sub_pos.mpr hhigh) hvM]
    have he : FamilyFirmsWanted.professionalWelfare vM k 0 φbar (vM / k) =
        vM * (1 - φbar) + vM ^ 2 / (2 * k) := by
      unfold FamilyFirmsWanted.professionalWelfare
      field_simp
      ring
    refine ⟨⟨by simp, ⟨hvk.le, hqφ⟩, ⟨hvk.le, by linarith⟩⟩,
      hp, ?_, he, ?_, ?_, ?_, ?_, ?_⟩
    · rw [one_mul, min_eq_right hqφ]
    · intro α hα w hw m hm hp hmrule
      exact (third_bound_unique vM k φbar w m hvM hk hw).1
    · intro α hα w hw m hm hp hmrule he
      have hmopt := (third_bound_unique vM k φbar w m hvM hk hw).2 he
      have hb := hmonitor α m hmrule
      rw [hmopt.2] at hb
      nlinarith
    · intro α hα w hw m hm hp hmrule he
      exact (third_bound_unique vM k φbar w m hvM hk hw).2 he
    · simp only [FamilyFirmsWanted.managerPayoff, zero_mul, zero_add]
    · nlinarith [mul_pos (sub_pos.mpr hhigh) hvM]

end MathlibExt.Economics.ProfessionalManagerWanted
