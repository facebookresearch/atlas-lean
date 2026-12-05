/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# The positive zero of a running integral with an increasing integrand

Let `q : ℝ → ℝ` be continuous on `[0, ∞)` with `q 0 < 0`, and let `F t = ∫ s in 0..t, q s`. If
`F t → ∞` as `t → ∞`, then `F` has a positive zero (`exists_pos_integral_eq_zero`). If moreover
`q` is strictly increasing on `[0, ∞)`, the positive zero is unique
(`existsUnique_pos_integral_eq_zero`), and `q` is positive there
(`pos_of_integral_eq_zero`): before the zero `F` first decreases while `q < 0` and then
increases while `q > 0`.

In the entry–exit (way-in/way-out) function of geometric singular perturbation theory, `q` is the
normal eigenvalue along a slow orbit on a critical manifold and the positive zero of `F` is the
exit time (Schecter 2021, Proposition 1).

## Main results

* `pos_of_integral_eq_zero`: a strictly increasing continuous `q` with `∫ s in 0..t, q s = 0`
  for some `t > 0` is positive at `t`.
* `exists_pos_integral_eq_zero`: `q 0 < 0` and `F t → ∞` give a positive zero of `F`.
* `existsUnique_pos_integral_eq_zero`: with `q` strictly increasing that zero is unique.

## References

* S. Schecter, *Geometric singular perturbation theory analysis of an epidemic model with
  spontaneous human behavioral change*, J. Math. Biol. 82 (2021), article 54, Sect. 6.2 (proof of
  Proposition 1).
-/

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology

namespace MathlibExt.RunningIntegralZero

/-- **The integrand is positive at a positive zero.** If `q` is continuous and strictly increasing
on `[0, t]` with `t > 0` and `∫ s in 0..t, q s = 0`, then `q t > 0`.

Source: Schecter (2021), J. Math. Biol. 82:54, Sect. 6.2 (proof of Proposition 1). -/
theorem pos_of_integral_eq_zero {q : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hq : ContinuousOn q (Icc 0 t)) (hmono : StrictMonoOn q (Icc 0 t))
    (h : ∫ s in (0 : ℝ)..t, q s = 0) : 0 < q t := by
  by_contra hle
  have hneg : ∀ s ∈ Ioo 0 t, 0 < -q s := fun s hs => by
    have := hmono ⟨hs.1.le, hs.2.le⟩ ⟨ht.le, le_rfl⟩ hs.2
    linarith [not_lt.mp hle]
  have hint : IntervalIntegrable (fun s => -q s) volume 0 t :=
    hq.neg.intervalIntegrable_of_Icc ht.le
  have hpos := intervalIntegral_pos_of_pos_on hint hneg ht
  rw [intervalIntegral.integral_neg, h] at hpos
  simp at hpos

/-- The running integral `t ↦ ∫ s in 0..t, q s` of a function continuous on `[0, ∞)` is
continuous on `[0, T]` for `T ≥ 0`. -/
private theorem continuousOn_integral {q : ℝ → ℝ} (hq : ContinuousOn q (Ici 0)) {T : ℝ}
    (hT : 0 ≤ T) : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, q s) (Icc 0 T) := by
  have h := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T) (μ := volume)
    ((hq.mono Icc_subset_Ici_self).integrableOn_compact (isCompact_Icc (a := 0) (b := T))
      |>.mono_set (by rw [uIcc_of_le hT]))
  rwa [uIcc_of_le hT] at h

/-- **A positive zero of the running integral.** If `q` is continuous on `[0, ∞)`, `q 0 < 0` and
`∫ s in 0..t, q s → ∞` as `t → ∞`, then `∫ s in 0..t₁, q s = 0` for some `t₁ > 0`.

Source: Schecter (2021), J. Math. Biol. 82:54, Sect. 6.2 (proof of Proposition 1). -/
theorem exists_pos_integral_eq_zero {q : ℝ → ℝ} (hq : ContinuousOn q (Ici 0)) (h0 : q 0 < 0)
    (htop : Tendsto (fun t => ∫ s in (0 : ℝ)..t, q s) atTop atTop) :
    ∃ t, 0 < t ∧ ∫ s in (0 : ℝ)..t, q s = 0 := by
  have hev : ∀ᶠ s in 𝓝[≥] (0 : ℝ), q s < 0 := (hq 0 (mem_Ici.2 le_rfl)).eventually_lt_const h0
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  have hδ0 : (0 : ℝ) < δ := hδ
  have hFδ : ∫ s in (0 : ℝ)..δ, q s < 0 := by
    have hint : IntervalIntegrable (fun s => -q s) volume 0 δ :=
      (hq.mono Icc_subset_Ici_self).neg.intervalIntegrable_of_Icc hδ0.le
    have hpos := intervalIntegral_pos_of_pos_on hint
      (fun s hs => neg_pos.2 (hsub ⟨hs.1.le, hs.2.le⟩)) hδ0
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  obtain ⟨T, hT, hTδ⟩ := ((htop.eventually_gt_atTop 0).and (eventually_ge_atTop δ)).exists
  have hcont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, q s) (Icc δ T) :=
    (continuousOn_integral hq (hδ0.le.trans hTδ)).mono (fun s hs => ⟨hδ0.le.trans hs.1, hs.2⟩)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hTδ hcont ⟨hFδ.le, hT.le⟩
  exact ⟨t, hδ0.trans_le ht.1, hFt⟩

/-- **Exactly one positive zero.** If `q` is continuous and strictly increasing on `[0, ∞)`,
`q 0 < 0` and `∫ s in 0..t, q s → ∞` as `t → ∞`, then there is exactly one `t₁ > 0` with
`∫ s in 0..t₁, q s = 0`.

Source: Schecter (2021), J. Math. Biol. 82:54, Sect. 6.2 (proof of Proposition 1). -/
theorem existsUnique_pos_integral_eq_zero {q : ℝ → ℝ} (hq : ContinuousOn q (Ici 0))
    (hmono : StrictMonoOn q (Ici 0)) (h0 : q 0 < 0)
    (htop : Tendsto (fun t => ∫ s in (0 : ℝ)..t, q s) atTop atTop) :
    ∃! t, 0 < t ∧ ∫ s in (0 : ℝ)..t, q s = 0 := by
  obtain ⟨t, ht, hFt⟩ := exists_pos_integral_eq_zero hq h0 htop
  -- two positive zeros `a < b` are impossible: `q a > 0`, so `∫ s in a..b, q s > 0`
  have key : ∀ a b, 0 < a → a < b → ∫ s in (0 : ℝ)..a, q s = 0 →
      ∫ s in (0 : ℝ)..b, q s = 0 → False := by
    intro a b ha hab hFa hFb
    have hqa : 0 < q a := pos_of_integral_eq_zero ha (hq.mono Icc_subset_Ici_self)
      (hmono.mono Icc_subset_Ici_self) hFa
    have hint : ∀ c, 0 ≤ c → IntervalIntegrable q volume 0 c := fun c hc =>
      (hq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hc
    have hsplit : ∫ s in a..b, q s = 0 := by
      rw [← intervalIntegral.integral_interval_sub_left (hint b (ha.le.trans hab.le))
        (hint a ha.le), hFa, hFb, sub_zero]
    have hpos : 0 < ∫ s in a..b, q s :=
      intervalIntegral_pos_of_pos_on
        ((hq.mono (fun s (hs : s ∈ Icc a b) => mem_Ici.2 (ha.le.trans hs.1)))
          |>.intervalIntegrable_of_Icc hab.le)
        (fun s hs => hqa.trans (hmono ha.le (ha.le.trans hs.1.le) hs.1)) hab
    linarith
  refine ⟨t, ⟨ht, hFt⟩, fun u ⟨hu, hFu⟩ => ?_⟩
  rcases lt_trichotomy u t with h | h | h
  · exact (key u t hu h hFu hFt).elim
  · exact h
  · exact (key t u ht h hFt hFu).elim

end MathlibExt.RunningIntegralZero
