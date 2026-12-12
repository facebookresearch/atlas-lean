/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Integration.LeibnizRectangle
import MathlibExt.Analysis.ODE.GronwallIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Regular Volterra equations of the first kind

Only the triangle `0 ≤ s ≤ t` is used. Splitting the integral at the observation time separates
its moving endpoint from its parameter derivative. A nonvanishing diagonal then gives uniqueness
among continuous solutions, by the integral form of Gronwall's inequality.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Volterra

/-- **Regular Volterra kernel.** A pair of real functions `K(s,t), D(s,t)` is regular if:
`K` is continuous on `0 ≤ s ≤ t`;
`D` is continuous on the same triangle; and
for every `s ≥ 0` and `t ≥ s`, `K(s,·)` has derivative `D(s,t)` relative to `[s,∞)` at `t`.
Values outside the triangle are unrestricted. The diagonal
value is the continuous trace from within the triangle.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, regularity of the averaged kernel in the proof of equation (16). -/
structure RegularKernel (K D : ℝ × ℝ → ℝ) : Prop where
  continuous_kernel : ContinuousOn K {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}
  continuous_partial : ContinuousOn D {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}
  hasDeriv : ∀ s, 0 ≤ s → ∀ t, s ≤ t → HasDerivWithinAt (fun u => K (s, u)) (D (s, t)) (Ici s) t

private theorem moving_part {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in t..u, F (s, u)) (F (t, t)) (Icc t (t + 1)) t := by
  let A (u : ℝ) := ∫ r in (0 : ℝ)..1, F ((u - t) * r + t, u)
  have hA : ContinuousOn A (Icc t (t + 1)) := by
    apply intervalIntegral.continuousOn_integral_on_rectangle zero_le_one
    apply hF.comp (show Continuous (fun p : ℝ × ℝ => ((p.2 - t) * p.1 + t, p.2)) by
      fun_prop).continuousOn
    intro p hp
    obtain ⟨⟨hr, hr'⟩, hu, _⟩ := hp
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hu) hr],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hr')]⟩
  have hscaled (u : ℝ) : (u - t) * A u = ∫ s in t..u, F (s, u) := by
    simpa [A, smul_eq_mul] using intervalIntegral.smul_integral_comp_mul_add
      (a := 0) (b := 1) (fun s => F (s, u)) (u - t) t
  have ha : A t = F (t, t) := by simp [A]
  rw [hasDerivWithinAt_iff_tendsto_slope, ← ha]
  apply ((hA t ⟨le_rfl, by linarith⟩).mono sdiff_subset).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hut : u ≠ t := fun h => hu.2 (mem_singleton_iff.mpr h)
  simp [slope_def_field, ← hscaled, sub_ne_zero.mpr hut]

/-- **Differentiating a first-kind Volterra integral.**
Assume `K,D` are regular on `0 ≤ s ≤ t`.
Assume the real weight `g` is continuous on `[0,∞)`.
Fix `t ≥ 0`. The right derivative of
`∫₀ᵗ g(s) K(s,t) ds` is `g(t) K(t,t) + ∫₀ᵗ g(s) D(s,t) ds`. The derivative is taken relative
to `[t,t+1]`, which has the same right-hand neighborhoods at `t` as `[t,∞)`.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, equation (16); the differentiated, second-kind form is derived here. -/
theorem RegularKernel.hasDerivWithinAt_integral {K D : ℝ × ℝ → ℝ} (h : RegularKernel K D)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, g s * K (s, u))
      (g t * K (t, t) + ∫ s in (0 : ℝ)..t, g s * D (s, t)) (Icc t (t + 1)) t := by
  have hc := hg.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} (Ici 0) from fun _ hp => hp.1)
  have hf := hc.mul h.continuous_kernel
  have hd := hc.mul h.continuous_partial
  have sub : Icc 0 t ×ˢ Icc t (t + 1) ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
    fun _ hp => ⟨hp.1.1, hp.1.2.trans hp.2.1⟩
  have hfix := intervalIntegral.hasDerivWithinAt_integral_on_rectangle
    (f := fun s u => g s * K (s, u)) (p := fun s u => g s * D (s, u)) ht
    (hf.mono sub) (hd.mono sub) (fun s hs u hu =>
      ((h.hasDeriv s hs.1 u (hs.2.trans hu.1)).const_mul (g s)).mono
        (fun _ hv => hs.2.trans hv.1)) (y := t) ⟨le_rfl, by linarith⟩
  refine ((moving_part hf ht).add hfix).congr_of_mem ?_ ⟨le_rfl, by linarith⟩
  intro u hu
  have hs : ContinuousOn (fun s => g s * K (s, u)) (Icc 0 u) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs.1, hs.2⟩
  have h₁ := (hs.mono (Icc_subset_Icc_right hu.1)).intervalIntegrable_of_Icc (μ := volume) ht
  have h₂ := (hs.mono (Icc_subset_Icc_left ht)).intervalIntegrable_of_Icc (μ := volume) hu.1
  change _ = (∫ s in t..u, g s * K (s, u)) + ∫ s in (0 : ℝ)..t, g s * K (s, u)
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

/-- **Uniqueness for a regular first-kind Volterra equation.**
Assume `K,D` are regular on `0 ≤ s ≤ t`.
Assume `K(t,t) ≠ 0` for all `t ≥ 0`.
Assume `g,h` are continuous on `[0,∞)`.
If their Volterra integrals agree at every nonnegative time, then the two functions agree there.

Sources: Benedetto, Sacerdote and Zucca, [arXiv:1204.5307v2](https://arxiv.org/abs/1204.5307),
Theorem 2, uniqueness following equation (16); the proof here uses Gronwall's inequality. -/
theorem RegularKernel.eqOn_of_integral_eq {K D : ℝ × ℝ → ℝ} (reg : RegularKernel K D)
    (diag : ∀ t, 0 ≤ t → K (t, t) ≠ 0) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Ici 0)) (hh : ContinuousOn h (Ici 0))
    (heq : ∀ t, 0 ≤ t → (∫ s in (0 : ℝ)..t, g s * K (s, t)) = ∫ s in (0 : ℝ)..t, h s * K (s, t)) :
    EqOn g h (Ici 0) := by
  let v s := g s - h s
  have hv : ContinuousOn v (Ici 0) := hg.sub hh
  have slice {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f {p | 0 ≤ p.1 ∧ p.1 ≤ p.2}) (t : ℝ) :
      ContinuousOn (fun s => f (s, t)) (Icc 0 t) :=
    hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hs => ⟨hs.1, hs.2⟩
  have hzero (t : ℝ) (ht : 0 ≤ t) : (∫ s in (0 : ℝ)..t, v s * K (s, t)) = 0 := by
    simp only [v, sub_mul]
    have cg := (hg.mono Icc_subset_Ici_self).mul (slice reg.continuous_kernel t)
    have ch := (hh.mono Icc_subset_Ici_self).mul (slice reg.continuous_kernel t)
    rw [intervalIntegral.integral_sub (f := fun s => g s * K (s, t))
      (g := fun s => h s * K (s, t))
      (cg.intervalIntegrable_of_Icc ht) (ch.intervalIntegrable_of_Icc ht),
      heq t ht, sub_self]
  have repr (t : ℝ) (ht : 0 ≤ t) : v t = -(∫ s in (0 : ℝ)..t, v s * (D (s, t) / K (t, t))) := by
    have hd := reg.hasDerivWithinAt_integral hv ht
    have hz : HasDerivWithinAt (fun u => ∫ s in (0 : ℝ)..u, v s * K (s, u)) 0 (Icc t (t + 1)) t :=
      (hasDerivWithinAt_const t _ (0 : ℝ)).congr_of_mem (fun u hu => hzero u (ht.trans hu.1))
        ⟨le_rfl, by linarith⟩
    have hu := uniqueDiffOn_Icc (show t < t + 1 by linarith) t ⟨le_rfl, by linarith⟩
    have e := (hd.derivWithin hu).symm.trans (hz.derivWithin hu)
    simp_rw [← mul_div_assoc, intervalIntegral.integral_div]
    apply (eq_neg_iff_add_eq_zero).2
    field_simp [diag t ht]
    linarith
  intro T hT
  let c := (Icc 0 T ×ˢ Icc 0 T) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}
  have hc : IsCompact c := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst continuous_snd)
  have hsub : c ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} := fun _ hp => ⟨hp.1.1.1, hp.2⟩
  have hcK : ContinuousOn (fun p : ℝ × ℝ => K (p.2, p.2)) c :=
    reg.continuous_kernel.comp (continuous_snd.prodMk continuous_snd).continuousOn
      fun _ hp => ⟨hp.1.2.1, le_rfl⟩
  obtain ⟨B, hB⟩ := hc.bddAbove_image (((reg.continuous_partial.mono hsub).div hcK
    (fun p hp => diag p.2 hp.1.2.1)).abs)
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) : |v t| ≤ 0 + max B 0 * ∫ s in (0 : ℝ)..t, |v s| := by
    conv_lhs => rw [repr t ht.1, abs_neg]
    rw [zero_add, ← intervalIntegral.integral_const_mul]
    apply (intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    have hvc : ContinuousOn v (Icc 0 t) := hv.mono Icc_subset_Ici_self
    apply intervalIntegral.integral_mono_on ht.1
      ((hvc.mul ((slice reg.continuous_partial t).div_const _)).abs.intervalIntegrable_of_Icc ht.1)
      ((continuousOn_const.mul hvc.abs).intervalIntegrable_of_Icc ht.1)
    intro s hs
    change |v s * (D (s, t) / K (t, t))| ≤ max B 0 * |v s|
    rw [abs_mul, mul_comm (max B 0)]
    exact mul_le_mul_of_nonneg_left ((hB ⟨(s, t), ⟨⟨⟨hs.1, hs.2.trans ht.2⟩, ht⟩, hs.2⟩, rfl⟩).trans
      (le_max_left _ _)) (abs_nonneg _)
  have hz := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (le_max_right B 0)
    ((hv.abs.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc)
    (fun t _ => abs_nonneg (v t))
    bound T ⟨hT, le_rfl⟩
  simpa [v, abs_nonpos_iff, sub_eq_zero] using hz

end Volterra
