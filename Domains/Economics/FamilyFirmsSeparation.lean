/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.FamilyFirms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When a founder separates ownership from management

In Burkart, Panunzi and Shleifer's model of family firms, with positive professional revenues, a
nonnegative outside utility and nonnegative wages, the founder compares his welfare under family
management, $v_F + B$, with that of the best arrangement under a professional manager. If the
family's revenues plus its amenity exceed the professional's revenues net of his outside utility,
$v_M - c$, he never separates ownership from management; if the welfare $v_M^2/(2k)$ of separation
under no legal protection exceeds them, he always separates, whatever the legal protection.

## Main results

* `ownership_management_separation`: the two claims, for positive professional revenues, a
  nonnegative outside utility and nonnegative wages.

## Implementation notes

* The model's notions are `familyWelfare`, `managerParticipates` and `professionalWelfare`, in
  `MathlibExt.Economics.FamilyFirmsWanted`, from the modules `Domains.Economics.FamilyFirms` and
  `Domains.Economics.ProfessionalManager`.
* An arrangement under a professional manager is a retained stake `α ∈ [0, 1]`, a wage rate
  `w ≥ 0` and the date-2 monitoring `m = min φbar (α * vM / k)` in `[0, φbar]`, which the manager
  accepts (`managerParticipates`), as in `professionalManager_stake_wage_and_monitoring`.
* The proof takes family welfare and the participation constraint from
  `founderManagement_payoffs_and_monitoring`, and the optimal arrangement and its welfare in each of
  the three regimes of legal protection from `professionalManager_stake_wage_and_monitoring`.

## References

* M. Burkart, F. Panunzi and A. Shleifer, *Family Firms*, Journal of Finance 58(5):2167–2201
  (2003), the authors' accepted manuscript at LSE Research Online, eprint 69549, Proposition 1
  (p. 18) and its proof (appendix, p. 50).
-/

public section

namespace Domains.Economics.FamilyFirms

open MathlibExt.Economics.FamilyFirmsWanted MathlibExt.Economics.ProfessionalManagerWanted

/-- **When a founder separates ownership from management.** In the founder succession model of
Burkart, Panunzi and Shleifer, a founder keeps management in the family, with revenues $v_F$ and an
amenity $B$ to the family, or hires a professional manager, with revenues $v_M > 0$, whose outside
utility net of any amenity is $c \ge 0$. Monitoring with intensity $m$ costs $k m^2/2$, with
$k > 0$; the law caps diversion at a fraction $\bar\phi \in [0, 1]$ of revenues; and, as in the
model, $v_M - c > v_F$ and $v_M/k + c/v_M < 1$.

Under family management, with a retained stake $\alpha \in [0, 1]$ and diversion
$\phi \in [0, \bar\phi]$, the founder's welfare is
$V^{NS} = \alpha(1 - \phi)v_F + \phi v_F + (1 - \alpha)(1 - \phi)v_F + B$. An arrangement under a
professional manager is a retained stake $\alpha \in [0, 1]$ and a wage rate $w \ge 0$, with the
date-$2$ monitoring $m = \min\{\bar\phi, \alpha v_M/k\} \in [0, \bar\phi]$, that the manager
accepts, $(w + \bar\phi - m)v_M \ge c$; it gives the founder $V^S = (1 - w - \bar\phi + m)v_M -
k m^2/2$. Then, whatever $\bar\phi \in [0, 1]$:

1. if $v_F + B > v_M - c$, ownership and management are never separated: every arrangement under
   a professional manager gives $V^S < V^{NS}$, for every retained stake and diversion under family
   management;
2. if $v_M^2/(2k) > v_F + B$, ownership and management are always separated: some arrangement
   under a professional manager gives the largest $V^S$ of all of them, and $V^S > V^{NS}$ for every
   retained stake and diversion under family management.

Source: M. Burkart, F. Panunzi and A. Shleifer, "Family Firms", Journal of Finance 58(5):2167–2201
(2003), doi:10.1111/1540-6261.00601, in the authors' accepted manuscript at LSE Research Online,
eprint 69549 (the version read): Proposition 1 (Section II.B, p. 18), which states the two claims
with weak inequalities, $v_F + B \ge v_M - c$ and $v_M^2/2k \ge v_F + B$; its proof (appendix,
p. 50) compares $V^{NS} = v_F + B$ (Lemma 1, p. 13) with the optimal $V^S$ of Lemma 2 (pp. 16–17)
and argues the strict cases, which are stated here. The model's hypotheses are those of Lemma 2:
$v_M > 0$ and $c \ge 0$, implicit in its thresholds, and $w \ge 0$; the source's footnote 6 also
assumes $\bar\phi + w < 1$, which is not imposed here. -/
theorem ownership_management_separation (vF vM B c k : ℝ)
    (hvM : 0 < vM) (hc : 0 ≤ c) (hk : 0 < k) (hproductive : vF < vM - c)
    (hparameters : vM / k + c / vM < 1) :
    (vM - c < vF + B →
      ∀ φbar ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Ici (0 : ℝ),
        ∀ m ∈ Set.Icc (0 : ℝ) φbar, managerParticipates vM c w φbar m →
          m = min φbar (α * vM / k) →
          ∀ α' ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) φbar,
            professionalWelfare vM k w φbar m < familyWelfare α' vF B φ) ∧
    (vF + B < vM ^ 2 / (2 * k) →
      ∀ φbar ∈ Set.Icc (0 : ℝ) 1, ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ Set.Ici (0 : ℝ),
        ∃ m ∈ Set.Icc (0 : ℝ) φbar, managerParticipates vM c w φbar m ∧
          m = min φbar (α * vM / k) ∧
          (∀ α' ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Ici (0 : ℝ), ∀ m' ∈ Set.Icc (0 : ℝ) φbar,
            managerParticipates vM c w' φbar m' → m' = min φbar (α' * vM / k) →
            professionalWelfare vM k w' φbar m' ≤ professionalWelfare vM k w φbar m) ∧
          ∀ α' ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ Set.Icc (0 : ℝ) φbar,
            familyWelfare α' vF B φ < professionalWelfare vM k w φbar m) := by
  -- Lemma 1: family management gives `vF + B`.
  have hfamily : ∀ φbar ∈ Set.Icc (0 : ℝ) 1, ∀ α' ∈ Set.Icc (0 : ℝ) 1,
      ∀ φ ∈ Set.Icc (0 : ℝ) φbar, familyWelfare α' vF B φ = vF + B :=
    fun φbar hφbar α' hα' φ hφ =>
      ((founderManagement_payoffs_and_monitoring α' vF vM B c k 0 φbar hα' hφbar hk hproductive
        hparameters).2.2.1 φ hφ).2.2
  -- Under a professional manager, participation caps the founder's welfare at `vM - c`.
  have hcap : ∀ φbar ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℝ,
      ∀ m ∈ Set.Icc (0 : ℝ) φbar, managerParticipates vM c w φbar m →
        professionalWelfare vM k w φbar m ≤ vM - c := by
    intro φbar hφbar α hα w m hm hpart
    have hiff := ((founderManagement_payoffs_and_monitoring α vF vM B c k w φbar hα hφbar hk
      hproductive hparameters).2.2.2.2.1 m hm).1 hvM.le
    have hc' := hiff.mp hpart
    have hcost : 0 ≤ k * m ^ 2 / 2 := by positivity
    have he : professionalWelfare vM k w φbar m =
        vM - (w + φbar - m) * vM - k * m ^ 2 / 2 := by
      unfold professionalWelfare
      ring
    linarith
  -- Assumption 2 gives `vM ^ 2 / k < vM - c`.
  have hA2 : vM ^ 2 / k < vM - c := by
    have h := mul_lt_mul_of_pos_left hparameters hvM
    have e1 : vM * (vM / k + c / vM) = vM ^ 2 / k + c := by
      field_simp
    rw [e1, mul_one] at h
    linarith
  have hhalf : vM ^ 2 / k = 2 * (vM ^ 2 / (2 * k)) := by
    field_simp
  have hhalf0 : 0 ≤ vM ^ 2 / (2 * k) := by positivity
  refine ⟨?_, ?_⟩
  · intro hB φbar hφbar α hα w _ m hm hpart _ α' hα' φ hφ
    rw [hfamily φbar hφbar α' hα' φ hφ]
    exact (hcap φbar hφbar α hα w m hm hpart).trans_lt hB
  · intro hB φbar hφbar
    obtain ⟨h1, h2, h3⟩ :=
      professionalManager_stake_wage_and_monitoring vM c k φbar hvM hc hk hφbar hparameters
    rcases le_or_gt φbar (c / vM) with hlow | hmid
    · -- Strong legal protection: the optimal arrangement gives `vM - c`.
      obtain ⟨⟨hα, hw, hm, -⟩, hpart, hcons, hval, hopt, -, -, -⟩ := h1 hlow
      refine ⟨0, hα, c / vM - φbar, Set.mem_Ici.mpr hw, 0, hm, hpart, hcons,
        fun α' hα' w' hw' m' hm' hpart' hcons' => ?_, fun α' hα' φ hφ => ?_⟩
      · rw [hval]
        exact hopt α' hα' w' hw' m' hm' hpart' hcons'
      · rw [hfamily φbar hφbar α' hα' φ hφ, hval]
        linarith
    rcases le_or_gt φbar (c / vM + vM / k) with hle | hhigh
    · -- Moderate legal protection: monitoring costs at most `vM ^ 2 / (2 * k)`.
      obtain ⟨⟨hα, hm, -⟩, hpart, hcons, hval, hopt, -, -, -⟩ := h2 hmid hle
      refine ⟨k / vM * (φbar - c / vM), hα, 0, Set.mem_Ici.mpr le_rfl, φbar - c / vM, hm, hpart,
        hcons, fun α' hα' w' hw' m' hm' hpart' hcons' => ?_, fun α' hα' φ hφ => ?_⟩
      · rw [hval]
        exact hopt α' hα' w' hw' m' hm' hpart' hcons'
      · rw [hfamily φbar hφbar α' hα' φ hφ, hval]
        have hd0 : 0 ≤ φbar - c / vM := hm.1
        have hd : φbar - c / vM ≤ vM / k := by linarith
        have hsq : (φbar - c / vM) ^ 2 ≤ (vM / k) ^ 2 := pow_le_pow_left₀ hd0 hd 2
        have hcost : k / 2 * (φbar - c / vM) ^ 2 ≤ vM ^ 2 / (2 * k) := by
          have e : k / 2 * (vM / k) ^ 2 = vM ^ 2 / (2 * k) := by
            field_simp
          rw [← e]
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        linarith
    · -- Weak legal protection: the founder keeps all shares and monitors with `vM / k`.
      obtain ⟨⟨hα, hm, -⟩, hpart, hcons, hval, hopt, -, -, -, -⟩ := h3 hhigh
      refine ⟨1, hα, 0, Set.mem_Ici.mpr le_rfl, vM / k, hm, hpart, hcons,
        fun α' hα' w' hw' m' hm' hpart' hcons' => ?_, fun α' hα' φ hφ => ?_⟩
      · rw [hval]
        exact hopt α' hα' w' hw' m' hm' hpart' hcons'
      · rw [hfamily φbar hφbar α' hα' φ hφ, hval]
        have h0 : 0 ≤ vM * (1 - φbar) := mul_nonneg hvM.le (by linarith [hφbar.2])
        linarith

end Domains.Economics.FamilyFirms
