/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.Analysis.Calculus.SmoothEnvelope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
# Envelope inequalities at an optimal choice

Let `V t = MathlibExt.Envelope.valueFunction F U t` be the value function over the choice set
`U`, with `U` nonempty and each fibre `F (·, s)` bounded above on `U` for `s ∈ [0, 1]`. Let
`t ∈ [0, 1]` with `xstar ∈ U` attaining the supremum. If the partial derivative `ft`
of `s ↦ F (xstar, s)` at `t` exists within `[0, 1]`, then, if `0 < t`, a left derivative of `V`
at `t` is at most `ft`; if `t < 1`, a right derivative is at least `ft`; and if `0 < t < 1`,
the derivative equals `ft`. The difference `V - F (xstar, ·)` is minimized at `t`, so its
one-sided difference quotients have a sign; the inequalities follow by passing to the limit.

## Main results

* `MathlibExt.Envelope.envelope_inequalities_at_optimal_choice`

## References

* P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2)
  (2002), 583–601, https://doi.org/10.1111/1468-0262.00296, Section 2, Theorem 1 (p. 585).
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Envelope

set_option linter.unusedVariables false in
/-- **Envelope inequalities at an optimal choice.** Let `V t = valueFunction F U t` be the
value function over the choice set `U`, and let `t ∈ [0, 1]` with `xstar ∈ U` attaining the
supremum (`F (xstar, t) = V t`). Finiteness of `V` on `[0, 1]` is stated as `U` nonempty
(`hU`) together with each fibre bounded above (`hbdd`). If the partial derivative `ft` of
`s ↦ F (xstar, s)` at `t` exists within `[0, 1]` (one-sided at an endpoint), then:

- if `0 < t` and `V` has a left derivative at `t`, then `V'(t-) ≤ ft`;
- if `t < 1` and `V` has a right derivative at `t`, then `ft ≤ V'(t+)`;
- if `0 < t < 1` and `V` is differentiable at `t`, then `V'(t) = ft`.

Source: P. Milgrom and I. Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica
70(2) (2002), 583–601, https://doi.org/10.1111/1468-0262.00296, Section 2, Theorem 1
(p. 585). -/
theorem envelope_inequalities_at_optimal_choice
    {X : Type*} (F : X × ℝ → ℝ) (U : Set X)
    (hU : U.Nonempty)
    (hbdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, BddAbove ((fun x => F (x, t)) '' U))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (xstar : X) (hxU : xstar ∈ U)
    (hopt : F (xstar, t) = valueFunction F U t)
    (ft : ℝ)
    (hft : HasDerivWithinAt (fun s => F (xstar, s)) ft (Set.Icc 0 1) t) :
    (∀ Vl : ℝ, 0 < t →
      HasDerivWithinAt (valueFunction F U) Vl (Set.Icc 0 t) t → Vl ≤ ft) ∧
    (∀ Vr : ℝ, t < 1 →
      HasDerivWithinAt (valueFunction F U) Vr (Set.Icc t 1) t → ft ≤ Vr) ∧
    (∀ v' : ℝ, 0 < t → t < 1 →
      HasDerivWithinAt (valueFunction F U) v' (Set.Icc 0 1) t → v' = ft) := by
  obtain ⟨ht0le, ht1le⟩ := ht
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, F (xstar, s) ≤ valueFunction F U s := by
    intro s hs
    exact le_csSup (hbdd s hs) (Set.mem_image_of_mem _ hxU)
  have hleft : Set.Icc (0 : ℝ) t \ {t} = Set.Ico 0 t := Set.Icc_sdiff_right
  have hright : Set.Icc t (1 : ℝ) \ {t} = Set.Ioc t 1 := Set.Icc_sdiff_left
  have key_left : ∀ Vl : ℝ, 0 < t →
      HasDerivWithinAt (valueFunction F U) Vl (Set.Icc 0 t) t → Vl ≤ ft := by
    intro Vl ht0 hV
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht1le
    have hf' : HasDerivWithinAt (fun s => F (xstar, s)) ft (Set.Icc 0 t) t :=
      hft.mono hsub
    have hg : HasDerivWithinAt (valueFunction F U - fun s => F (xstar, s)) (Vl - ft)
        (Set.Icc 0 t) t := hV.sub hf'
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hg
    have : (𝓝[Set.Icc (0 : ℝ) t \ {t}] t).NeBot := by
      rw [hleft]
      exact right_nhdsWithin_Ico_neBot ht0
    have hnonpos : Vl - ft ≤ 0 := by
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hleft, Set.mem_Ico] at hs
      obtain ⟨hs0, hst⟩ := hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0, le_trans (le_of_lt hst) ht1le⟩
      have hnum : 0 ≤ (valueFunction F U - fun s => F (xstar, s)) s
          - (valueFunction F U - fun s => F (xstar, s)) t := by
        have h := hle s hs01
        simp only [Pi.sub_apply]
        rw [hopt]
        linarith
      have hden : (s - t)⁻¹ ≤ 0 := by
        rw [inv_nonpos]
        exact le_of_lt (sub_neg.mpr hst)
      have hslope : slope (valueFunction F U - fun s => F (xstar, s)) t s
          = (s - t)⁻¹ * ((valueFunction F U - fun s => F (xstar, s)) s
            - (valueFunction F U - fun s => F (xstar, s)) t) := by
        simp only [slope_fun_def, smul_eq_mul, vsub_eq_sub]
      rw [hslope]
      exact mul_nonpos_of_nonpos_of_nonneg hden hnum
    linarith
  have key_right : ∀ Vr : ℝ, t < 1 →
      HasDerivWithinAt (valueFunction F U) Vr (Set.Icc t 1) t → ft ≤ Vr := by
    intro Vr ht1 hV
    have hsub : Set.Icc t (1 : ℝ) ⊆ Set.Icc 0 1 :=
      fun s hs => ⟨le_trans ht0le hs.1, hs.2⟩
    have hf' : HasDerivWithinAt (fun s => F (xstar, s)) ft (Set.Icc t 1) t :=
      hft.mono hsub
    have hg : HasDerivWithinAt (valueFunction F U - fun s => F (xstar, s)) (Vr - ft)
        (Set.Icc t 1) t := hV.sub hf'
    have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hg
    have : (𝓝[Set.Icc t (1 : ℝ) \ {t}] t).NeBot := by
      rw [hright]
      exact left_nhdsWithin_Ioc_neBot ht1
    have hnonneg : 0 ≤ Vr - ft := by
      apply ge_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hright, Set.mem_Ioc] at hs
      obtain ⟨hts, hs1⟩ := hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0le (le_of_lt hts), hs1⟩
      have hnum : 0 ≤ (valueFunction F U - fun s => F (xstar, s)) s
          - (valueFunction F U - fun s => F (xstar, s)) t := by
        have h := hle s hs01
        simp only [Pi.sub_apply]
        rw [hopt]
        linarith
      have hden : 0 ≤ (s - t)⁻¹ := by
        rw [inv_nonneg]
        exact le_of_lt (sub_pos.mpr hts)
      have hslope : slope (valueFunction F U - fun s => F (xstar, s)) t s
          = (s - t)⁻¹ * ((valueFunction F U - fun s => F (xstar, s)) s
            - (valueFunction F U - fun s => F (xstar, s)) t) := by
        simp only [slope_fun_def, smul_eq_mul, vsub_eq_sub]
      rw [hslope]
      exact mul_nonneg hden hnum
    linarith
  refine ⟨key_left, key_right, ?_⟩
  intro v' ht0 ht1 hV
  have hsubL : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht1le
  have hsubR : Set.Icc t (1 : ℝ) ⊆ Set.Icc 0 1 :=
    fun s hs => ⟨le_trans ht0le hs.1, hs.2⟩
  have h1 : v' ≤ ft := key_left v' ht0 (hV.mono hsubL)
  have h2 : ft ≤ v' := key_right v' ht1 (hV.mono hsubR)
  exact le_antisymm h1 h2

end MathlibExt.Envelope
