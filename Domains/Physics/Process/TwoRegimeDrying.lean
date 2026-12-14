/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PhyslibExt.Engineering.Process.DryingMoistureTrajectory

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Piecewise

/-!
# Two-regime drying with an equilibrium floor

We verify the closed-form moisture trajectory under the stipulated constant and linear
falling-rate laws. The switch is internal only when the initial moisture exceeds the
critical moisture. Fixed water activity enters only through the constant equilibrium
moisture content.

## References

- *AENG 252*, Lecture 05, *Drying – Grain Drying, Types of Drying, Types of Dryers,
  Importance of Drying*, section “Drying rate periods”, for the regimes and terminology.
  <http://eagri.org/eagri50/AENG252/lec14.html>
-/

public section

open Filter Set
open scoped Topology

namespace Engineering.Process.Drying

private lemma hasDerivAt_falling (Xeq Xstart kd tstart t : ℝ) :
    HasDerivAt (fun s ↦ Xeq + (Xstart - Xeq) * Real.exp (-kd * (s - tstart)))
      (-kd * ((Xeq + (Xstart - Xeq) * Real.exp (-kd * (t - tstart))) - Xeq)) t := by
  have harg : HasDerivAt (fun s ↦ -kd * (s - tstart)) (-kd) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const tstart).const_mul (-kd)
  convert (harg.exp.const_mul (Xstart - Xeq)).const_add Xeq using 1
  ring

/-- **Two-regime drying with an equilibrium floor.** Fix the equilibrium moisture
`Xeq ≥ 0` at a given water activity, with `Xeq < Xc` and initial moisture `Xeq ≤ X0`.
Take dry-solid mass `ms`, area `A`, constant drying flux `Nc`, and falling-rate coefficient
`kd` all positive, and write `c = A * Nc / ms`. In consistent units, the closed-form
`moistureTrajectory` starts at `X0`, is continuous, and never falls below `Xeq`.

* If `Xc < X0`, the switch time `tc = (X0 - Xc) / c` is positive and the trajectory reaches
  `Xc` there. The linear branch has derivative `-c` before `tc`. The exponential branch,
  `Xeq + (Xc - Xeq) * exp (-kd * (t - tc))` from the switch onwards, has derivative
  `-kd * (X(t) - Xeq)` for `tc < t`. The trajectory stays strictly above `Xeq`.
  Differentiability at `tc` and continuity of its derivative there each hold exactly
  when `kd * (Xc - Xeq) = c`.
* If `X0 ≤ Xc`, only the exponential from `X0` is used; the falling-rate law holds
  everywhere, including at time zero. In particular `X0 = Xc` does not require matching,
  and `X0 = Xeq` gives the constant equilibrium trajectory. When `Xeq < X0` the floor
  is strict in this regime too.

The formulas extend to all real times, so continuity, the floor and the stated branch
laws are proved on this extension. Starts below equilibrium are excluded. The regime
terminology follows *AENG 252*, Lecture 05, section “Drying rate periods”; the two rate
laws are stipulations, not rate constants derived from the lecture. -/
theorem two_regime_drying_with_equilibrium_floor {Xeq Xc X0 ms A Nc kd : ℝ}
    (_he : 0 ≤ Xeq) (hec : Xeq < Xc) (he0 : Xeq ≤ X0)
    (hms : 0 < ms) (hA : 0 < A) (hNc : 0 < Nc) (_hkd : 0 < kd) :
    let c := A * Nc / ms
    let tc := (X0 - Xc) / c
    let X := moistureTrajectory Xeq Xc X0 c kd
    X 0 = X0 ∧ Continuous X ∧ (∀ t, Xeq ≤ X t) ∧
      (Xc < X0 → 0 < tc ∧ X tc = Xc ∧
        (∀ t < tc, HasDerivAt X (-c) t) ∧
        (∀ t, tc < t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t, Xeq < X t) ∧
        (DifferentiableAt ℝ X tc ↔ kd * (Xc - Xeq) = c) ∧
        (ContinuousAt (deriv X) tc ↔ kd * (Xc - Xeq) = c)) ∧
      (X0 ≤ Xc → (∀ t, HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (X0 = Xeq → ∀ t, X t = Xeq) ∧ (Xeq < X0 → ∀ t, Xeq < X t)) := by
  dsimp only
  set c := A * Nc / ms
  set tc := (X0 - Xc) / c
  have hc : 0 < c := div_pos (mul_pos hA hNc) hms
  by_cases h : Xc < X0
  · rw [moistureTrajectory_of_critical_lt_initial h]
    let L : ℝ → ℝ := fun t ↦ X0 - c * t
    let R : ℝ → ℝ := fun t ↦ Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))
    set X := (Iic tc).piecewise L R
    have htc : 0 < tc := div_pos (sub_pos.mpr h) hc
    have hLtc : L tc = Xc := by
      dsimp [L, tc]
      rw [mul_comm c, div_mul_cancel₀ _ hc.ne', sub_sub_cancel]
    have hRtc : R tc = Xc := by simp [R]
    have hleft : EqOn X L (Iic tc) := piecewise_eqOn _ _ _
    have hright : EqOn X R (Ici tc) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · rw [hleft self_mem_Iic, hLtc, hRtc]
      · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr ht')
    have hL (t : ℝ) : HasDerivAt L (-c) t := by
      simpa [L] using ((hasDerivAt_id t).const_mul c).const_sub X0
    have hR (t : ℝ) : HasDerivAt R (-kd * (R t - Xeq)) t :=
      hasDerivAt_falling Xeq Xc kd tc t
    have hleftDeriv (t : ℝ) (ht : t < tc) : HasDerivAt X (-c) t :=
      (hL t).congr_of_eventuallyEq (eventually_lt_nhds ht |>.mono fun _ h' ↦ hleft h'.le)
    have hrightDeriv (t : ℝ) (ht : tc < t) : HasDerivAt X (-kd * (X t - Xeq)) t := by
      rw [hright ht.le]
      exact (hR t).congr_of_eventuallyEq (eventually_gt_nhds ht |>.mono fun _ h' ↦ hright h'.le)
    have hstrict (t : ℝ) : Xeq < X t := by
      by_cases ht : t ≤ tc
      · rw [hleft ht]
        calc
          Xeq < Xc := hec
          _ = L tc := hLtc.symm
          _ ≤ L t := sub_le_sub_left (mul_le_mul_of_nonneg_left ht hc.le) _
      · rw [hright (le_of_lt (lt_of_not_ge ht))]
        exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hec) (Real.exp_pos _))
    have hLcont : Continuous L := continuous_iff_continuousAt.mpr fun t ↦ (hL t).continuousAt
    have hRcont : Continuous R := continuous_iff_continuousAt.mpr fun t ↦ (hR t).continuousAt
    have hcont : Continuous X := hLcont.piecewise (by
      intro t ht
      have ht' : t = tc := frontier_Iic_subset tc ht
      rw [ht', hLtc, hRtc]) hRcont
    refine ⟨?_, hcont, fun t ↦ (hstrict t).le, ?_, fun h' ↦ (h.not_ge h').elim⟩
    · rw [hleft htc.le]
      simp [L]
    · intro _
      have hLjoin : HasDerivWithinAt X (-c) (Iic tc) tc :=
        (hL tc).hasDerivWithinAt.congr_of_mem hleft self_mem_Iic
      have hRjoin : HasDerivWithinAt X (-kd * (Xc - Xeq)) (Ici tc) tc := by
        simpa only [hRtc] using (hR tc).hasDerivWithinAt.congr_of_mem hright self_mem_Ici
      have hjoin (hm : kd * (Xc - Xeq) = c) : HasDerivAt X (-c) tc := by
        rw [neg_mul, hm] at hRjoin
        simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hLjoin.union hRjoin
      refine ⟨htc, (hleft self_mem_Iic).trans hLtc, hleftDeriv, hrightDeriv, hstrict, ?_, ?_⟩
      · refine ⟨fun hd ↦ ?_, fun hm ↦ (hjoin hm).differentiableAt⟩
        have hl := hLjoin.derivWithin (uniqueDiffWithinAt_Iic tc)
        have hr := hRjoin.derivWithin (uniqueDiffWithinAt_Ici tc)
        rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic tc)] at hl
        rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici tc)] at hr
        exact neg_injective (by simpa only [neg_mul] using hr.symm.trans hl)
      · let D : ℝ → ℝ := fun t ↦ -kd * (R t - Xeq)
        have hD : Continuous D := continuous_const.mul (hRcont.sub continuous_const)
        have hDtc : D tc = -kd * (Xc - Xeq) := by simp only [D, hRtc]
        have hDl (t : ℝ) (ht : t < tc) : deriv X t = -c := (hleftDeriv t ht).deriv
        have hDr (t : ℝ) (ht : tc < t) : deriv X t = D t := by
          rw [(hrightDeriv t ht).deriv, hright ht.le]
        constructor
        · intro hd
          have hl : deriv X tc = -c := tendsto_nhds_unique_of_eventuallyEq
            (hd.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds (x := -c))
            (eventually_nhdsWithin_of_forall hDl : deriv X =ᶠ[𝓝[<] tc] fun _ ↦ -c)
          have hr : deriv X tc = D tc := tendsto_nhds_unique_of_eventuallyEq
            (hd.tendsto.mono_left nhdsWithin_le_nhds)
            (hD.continuousAt.continuousWithinAt (s := Ioi tc))
            (eventually_nhdsWithin_of_forall hDr : deriv X =ᶠ[𝓝[>] tc] D)
          exact neg_injective (by simpa only [hDtc, neg_mul] using hr.symm.trans hl)
        · intro hm
          have hmatch : D tc = -c := by rw [hDtc, neg_mul, hm]
          have heq : deriv X = (Iic tc).piecewise (fun _ ↦ -c) D := by
            funext t
            rcases lt_trichotomy t tc with ht | rfl | ht
            · rw [hDl t ht, piecewise_eq_of_mem _ _ _ ht.le]
            · rw [(hjoin hm).deriv, piecewise_eq_of_mem _ _ _ self_mem_Iic]
            · rw [hDr t ht, piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)]
          rw [heq]
          exact (continuous_const.piecewise (by
            intro t ht
            have ht' : t = tc := frontier_Iic_subset tc ht
            rw [ht', hmatch]) hD).continuousAt
  · rw [moistureTrajectory_of_initial_le_critical (le_of_not_gt h)]
    set X : ℝ → ℝ := fun t ↦ Xeq + (X0 - Xeq) * Real.exp (-kd * t)
    have hderiv (t : ℝ) : HasDerivAt X (-kd * (X t - Xeq)) t := by
      simpa [X] using hasDerivAt_falling Xeq X0 kd 0 t
    have hcont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
    refine ⟨by simp [X], hcont, ?_, fun h' ↦ (h h').elim, ?_⟩
    · intro t
      exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he0) (Real.exp_pos _).le)
    · refine fun _ ↦ ⟨hderiv, ?_, ?_⟩
      · intro h' t
        simp [X, h']
      · intro h' t
        exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr h') (Real.exp_pos _))

end Engineering.Process.Drying

namespace WantedExt.Physics

open Engineering.Process.Drying

/-- At fixed water activity, let equilibrium moisture `Xeq ≥ 0`, initial moisture
`X0 ≥ Xeq`, and dry-solid mass `ms`, area `A`, constant drying flux `Nc`, and falling-rate
coefficient `kd` all be positive. Write `c = A * Nc / ms` and use the existing
`moistureTrajectory`, which starts at `X0` and is continuous on its real-time extension.

If `Xeq < Xc < X0`, the positive switch time is `tc = ms * (X0 - Xc) / (A * Nc)`.
For nonnegative times through `tc`, moisture is `X0 - c * t`, with derivative `-c`
before the switch, and reaches `Xc` at `tc`. From `tc` onwards it is
`Xeq + (Xc - Xeq) * exp (-kd * (t - tc))`, with derivative `-kd * (X(t) - Xeq)`
after the switch, and stays strictly above `Xeq`. Its derivative is continuous at
`tc` if and only if `kd * (Xc - Xeq) = c`.

If `Xeq ≤ X0 ≤ Xc`, use only `Xeq + (X0 - Xeq) * exp (-kd * t)` for `t ≥ 0`;
the falling-rate law holds even at zero, the equilibrium floor is preserved, and
`X0 = Xeq` is constant. Thus `X0 = Xc` has no interior switch and requires no
matching with the unused constant-rate slope. This includes `Xeq = X0 = Xc`.
Starts below equilibrium are excluded.

Source: *AENG 252*, Lecture 05, section “Drying rate periods”, for the regimes and
critical and equilibrium moisture terminology, <http://eagri.org/eagri50/AENG252/lec14.html>.
The constant and linear falling-rate laws and their rate constants are stipulated
empirical models, not formulas derived from the lecture. -/
public theorem twoRegime_drying_equilibriumFloor {Xeq Xc X0 ms A Nc kd : ℝ}
    (heq : 0 ≤ Xeq) (h0 : Xeq ≤ X0)
    (hms : 0 < ms) (hA : 0 < A) (hNc : 0 < Nc) (hkd : 0 < kd) :
    let c := A * Nc / ms
    let tc := ms * (X0 - Xc) / (A * Nc)
    let X := Engineering.Process.Drying.moistureTrajectory Xeq Xc X0 c kd
    X 0 = X0 ∧ Continuous X ∧
      (Xeq < Xc → Xc < X0 →
        0 < tc ∧ X tc = Xc ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ tc → X t = X0 - c * t) ∧
        (∀ t : ℝ, 0 ≤ t → t < tc → HasDerivAt X (-c) t) ∧
        (∀ t : ℝ, tc ≤ t →
          X t = Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc))) ∧
        (∀ t : ℝ, tc < t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq < X t) ∧
        (ContinuousAt (deriv X) tc ↔ kd * (Xc - Xeq) = c)) ∧
      (X0 ≤ Xc →
        (∀ t : ℝ, 0 ≤ t → X t = Xeq + (X0 - Xeq) * Real.exp (-kd * t)) ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt X (-kd * (X t - Xeq)) t) ∧
        (∀ t : ℝ, 0 ≤ t → Xeq ≤ X t) ∧
        (X0 = Xeq → ∀ t : ℝ, 0 ≤ t → X t = Xeq)) := by
  intro c tc X
  have hc : 0 < c := div_pos (mul_pos hA hNc) hms
  have htc_eq : tc = (X0 - Xc) / c := by
    simp only [tc, c]
    field_simp
  by_cases h : Xc < X0
  · let tc' := (X0 - Xc) / c
    let L : ℝ → ℝ := fun t ↦ X0 - c * t
    let R : ℝ → ℝ := fun t ↦ Xeq + (Xc - Xeq) * Real.exp (-kd * (t - tc'))
    have hX : X = (Iic tc').piecewise L R := moistureTrajectory_of_critical_lt_initial h
    have htc : 0 < tc' := div_pos (sub_pos.mpr h) hc
    have hLtc : L tc' = Xc := by
      simp only [L, tc']
      rw [mul_comm c, div_mul_cancel₀ _ hc.ne', sub_sub_cancel]
    have hRtc : R tc' = Xc := by simp [R]
    have hleft : EqOn X L (Iic tc') := by
      intro t ht
      rw [hX]
      exact piecewise_eq_of_mem _ _ _ ht
    have hright : EqOn X R (Ici tc') := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · rw [hleft self_mem_Iic, hLtc, hRtc]
      · rw [hX]
        exact piecewise_eq_of_notMem _ _ _ (not_le.mpr ht')
    have hL (t : ℝ) : HasDerivAt L (-c) t := by
      simpa [L] using ((hasDerivAt_id t).const_mul c).const_sub X0
    have hR (t : ℝ) : HasDerivAt R (-kd * (R t - Xeq)) t :=
      hasDerivAt_falling Xeq Xc kd tc' t
    have hLcont : Continuous L := continuous_iff_continuousAt.mpr fun t ↦ (hL t).continuousAt
    have hRcont : Continuous R := continuous_iff_continuousAt.mpr fun t ↦ (hR t).continuousAt
    have hcont : Continuous X := by
      rw [hX]
      exact hLcont.piecewise (by
        intro t ht
        have ht' : t = tc' := frontier_Iic_subset tc' ht
        rw [ht', hLtc, hRtc]) hRcont
    refine ⟨by rw [hleft htc.le]; simp [L], hcont, fun hec _ ↦ ?_, fun h' ↦ (h.not_ge h').elim⟩
    -- With `Xeq < Xc`, the derivative clauses come from `two_regime_drying_with_equilibrium_floor`.
    obtain ⟨-, -, -, hmain, -⟩ := two_regime_drying_with_equilibrium_floor heq hec h0 hms hA hNc hkd
    obtain ⟨-, hXtc, hld, hrd, hfloor, -, hdc⟩ := hmain h
    rw [htc_eq]
    exact ⟨htc, hXtc, fun t _ ht ↦ hleft ht, fun t _ ht ↦ hld t ht, fun t ht ↦ hright ht, hrd,
      fun t _ ↦ hfloor t, hdc⟩
  · have hX : X = fun t ↦ Xeq + (X0 - Xeq) * Real.exp (-kd * t) :=
      moistureTrajectory_of_initial_le_critical (le_of_not_gt h)
    have hderiv (t : ℝ) : HasDerivAt X (-kd * (X t - Xeq)) t := by
      rw [hX]
      simpa using hasDerivAt_falling Xeq X0 kd 0 t
    have hcont : Continuous X := continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt
    refine ⟨by simp [hX], hcont, fun _ h' ↦ (h h').elim, fun _ ↦ ⟨fun t _ ↦ by rw [hX],
      fun t _ ↦ hderiv t, fun t _ ↦ ?_, fun h' t _ ↦ by simp [hX, h']⟩⟩
    rw [hX]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h0) (Real.exp_pos _).le)

end WantedExt.Physics
