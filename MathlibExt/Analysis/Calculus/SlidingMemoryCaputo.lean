/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

/-! # The Caputo derivative with a sliding memory window

Unlike a fixed lower terminal, a window of fixed length commutes with translations in time.
The proof of zero mean uses the integrability of the kernel on the product of a period and a
memory window; it does not require a bounded classical derivative.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace SlidingMemoryCaputo

/-- **Caputo derivative with sliding memory.** For a real function `f` and real `L, α, t`,
use `f'(t)` if `α = 1`, and otherwise the integral of `(t − τ)^(−α) f'(τ)` from `t − L` to `t`,
divided by `Γ(1 − α)`. Its fractional-calculus interpretation is for `L > 0`, `0 < α < 1`,
locally absolutely continuous `f` and an integrable weighted derivative. The integral and the
ordinary derivative use Mathlib's zero convention where undefined.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §2.2 and Appendix A, Lemma 1. -/
noncomputable def caputo (L α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if α = 1 then deriv f t else (Real.Gamma (1 - α))⁻¹ *
    ∫ r in t - L..t, (t - r) ^ (-α) * deriv f r

private theorem lag_integral (L α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (∫ r in t - L..t, (t - r) ^ (-α) * deriv f r) =
      ∫ u in 0..L, u ^ (-α) * deriv f (t - u) := by
  simpa using (intervalIntegral.integral_comp_sub_left
    (a := 0) (b := L) (fun r : ℝ ↦ (t - r) ^ (-α) * deriv f r) t).symm

private theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro t
  rw [← deriv_comp_add_const f T t, show (fun x ↦ f (x + T)) = f from funext hp]

/-- **Preservation of periods.** For any real period `T` of `f : ℝ → ℝ` and all real `L, α`,
`T` is a period of the sliding-memory derivative too. This holds for the totalized integral;
no commensurability between `T` and `L` is needed.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §2.2 and Appendix A, Lemma 1. -/
theorem periodic {f : ℝ → ℝ} {T : ℝ} (hp : Function.Periodic f T) (L α : ℝ) :
    Function.Periodic (caputo L α f) T := by
  intro t
  by_cases h : α = 1
  · simpa [caputo, h] using periodic_deriv hp t
  simp only [caputo, h, ↓reduceIte, lag_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  simp only [show t + T - u = t - u + T by ring, periodic_deriv hp (t - u)]

/-- For all real `L, α, c, t`, the sliding-memory derivative of the constant `c` at `t` is zero.

Sources: Derived here from Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §2.2. -/
@[simp] theorem caputo_const (L α c t : ℝ) : caputo L α (fun _ ↦ c) t = 0 := by
  by_cases h : α = 1 <;> simp [caputo, h]

private theorem integrable_rectangle {T L α : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (ha : α < 1) (hp : Function.Periodic f T)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ (-α) * deriv f (p.1 - p.2))
      ((volume.restrict (Ioc a (a + T))).prod (volume.restrict (Ioc 0 L))) := by
  have hab : a ≤ a + T := by linarith
  have hg : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (-α) * deriv f (p.1 - p.2)) :=
    (measurable_snd.pow_const _).mul ((measurable_deriv f).comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff' hg.aestronglyMeasurable).2
  constructor
  · apply ae_of_all
    intro u
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
    have hi := ((hf (a - u) (a + T - u)).intervalIntegrable_deriv.comp_sub_right u).const_mul
      (u ^ (-α))
    simpa using hi
  · have hk : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 L :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hn : Function.Periodic (fun x ↦ ‖deriv f x‖) T :=
      fun x ↦ congrArg norm (periodic_deriv hp x)
    apply ((hk.norm.mul_const (∫ x in a..a + T, ‖deriv f x‖)).1).congr
    apply ae_of_all
    intro u
    simp only [Real.norm_eq_abs, abs_mul, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_sub_right (fun x ↦ |deriv f x|) u]
    simpa [sub_add_eq_add_sub] using (hn.intervalIntegral_add_eq (a - u) a).symm

/-- **Mean of the sliding-memory derivative.** Let `T, L > 0`, `0 < α ≤ 1`, and let `f : ℝ → ℝ`
be `T`-periodic and absolutely continuous on every compact interval. Then its sliding-memory
Caputo derivative is integrable on each interval `[a,a+T]` and has integral zero there, including
at order one with the ordinary-derivative convention.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, Appendix A, Lemma 1. -/
theorem integral_period {T L α : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hL : 0 < L)
    (hα : α ∈ Ioc 0 1) (hp : Function.Periodic f T)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (a : ℝ) :
    IntervalIntegrable (caputo L α f) volume a (a + T) ∧
      (∫ t in a..a + T, caputo L α f t) = 0 := by
  rcases hα.2.eq_or_lt with h | h
  · have heq : caputo L α f = deriv f := funext fun t ↦ by simp [caputo, h]
    rw [heq, (hf a (a + T)).integral_deriv_eq_sub, hp a, sub_self]
    exact ⟨(hf a (a + T)).intervalIntegrable_deriv, rfl⟩
  have hab : a ≤ a + T := by linarith
  have hi := integrable_rectangle (L := L) hT h hp hf a
  have hfrac (t : ℝ) : caputo L α f t = (Real.Gamma (1 - α))⁻¹ *
      ∫ u in 0..L, u ^ (-α) * deriv f (t - u) := by simp [caputo, h.ne, lag_integral]
  have inner (u : ℝ) : (∫ t in a..a + T, u ^ (-α) * deriv f (t - u)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
      (hf _ _).integral_deriv_eq_sub, show a + T - u = a - u + T by ring, hp]
    simp
  have hrect : IntegrableOn (fun p : ℝ × ℝ ↦ p.2 ^ (-α) * deriv f (p.1 - p.2))
      (uIoc a (a + T) ×ˢ uIoc 0 L) := by
    rwa [IntegrableOn, uIoc_of_le hab, uIoc_of_le hL.le, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    change Integrable (fun t ↦ caputo L α f t) _
    simpa only [hfrac, intervalIntegral.integral_of_le hL.le] using
      hi.integral_prod_left.const_mul (Real.Gamma (1 - α))⁻¹
  · simp_rw [hfrac]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap
      (F := fun t u : ℝ ↦ u ^ (-α) * deriv f (t - u)) hrect]
    simp_rw [inner]
    simp

private theorem window_max_nonneg {t L α : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (ha : 0 < α)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (hm : ∀ r, f r ≤ f t) :
    0 ≤ ∫ r in t - L..t, (t - r) ^ (-α) * deriv f r := by
  have hab : t - L ≤ t := by linarith
  by_cases hi : IntervalIntegrable (fun r ↦ (t - r) ^ (-α) * deriv f r) volume (t - L) t
  swap
  · rw [intervalIntegral.integral_undef hi]
  let w (e r : ℝ) := (max e (t - r)) ^ (-α)
  have hcut (e : ℝ) (he : 0 < e) : 0 ≤ ∫ r in t - L..t, w e r * deriv f r := by
    have hmon : Monotone (w e) := by
      intro r s hrs
      exact Real.rpow_le_rpow_of_nonpos (he.trans_le (le_max_left _ _))
        (max_le_max_left _ (sub_le_sub_left hrs _)) (neg_nonpos.2 ha.le)
    obtain ⟨c, _, hc⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
      hab (f := w e) (Real.rpow_nonneg (he.le.trans (le_max_left _ _)) _) (hmon.monotoneOn _)
      (hf (t - L) t).intervalIntegrable_deriv
    rw [hc, (hf c t).integral_deriv_eq_sub]
    exact mul_nonneg (Real.rpow_nonneg (he.le.trans (le_max_left _ _)) _) (sub_nonneg.2 (hm c))
  apply ge_of_tendsto (f := fun e : ℝ ↦ ∫ r in t - L..t, w e r * deriv f r)
    (x := 𝓝[>] 0) ?_ (eventually_mem_nhdsWithin.mono fun _ he ↦ hcut _ he)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun r ↦ ‖(t - r) ^ (-α) * deriv f r‖)
  · exact Eventually.of_forall fun e ↦
      (((measurable_const.max (measurable_const.sub measurable_id)).pow_const _).mul
        (measurable_deriv f)).aestronglyMeasurable
  · filter_upwards [eventually_mem_nhdsWithin] with e he
    filter_upwards [Measure.ae_ne volume t] with r hrt hr
    have hr' : r < t := lt_of_le_of_ne (uIoc_of_le hab ▸ hr : r ∈ Ioc (t - L) t).2 hrt
    have ht := sub_pos.2 hr'
    simp only [w, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (ht.le.trans (le_max_right _ _)) (-α)),
      abs_of_nonneg (Real.rpow_nonneg ht.le (-α))]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos ht (le_max_right _ _) (neg_nonpos.2 ha.le)) (abs_nonneg _)
  · exact hi.norm
  · filter_upwards [Measure.ae_ne volume t] with r hrt hr
    have hr' : r < t := lt_of_le_of_ne (uIoc_of_le hab ▸ hr : r ∈ Ioc (t - L) t).2 hrt
    have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < t - r :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hr'))
    exact tendsto_const_nhds.congr' (he.mono fun e he' ↦ by simp [w, max_eq_right he'.le])

/-- **Extremum principle.** Let `t` be a global maximum of a locally absolutely continuous real
function `f`, with `L > 0` and `0 < α < 1`. If `(t − r)^(−α) f'(r)` is integrable on `[t−L,t]`,
the finite sliding-memory Caputo derivative is nonnegative. Otherwise Mathlib assigns its Bochner
integral the value zero, so the inequality still holds but does not assert that a finite derivative
exists. For example, for `f(r) = −√|r|`, `t = 0` and `α = 1/2`, the integrand is `1/(2|r|)`
for `−L < r < 0`, and is not integrable up to zero.

Sources: Derived here by truncation of the kernel in Elgindy, Al Nuwairan and Ching,
arXiv:2508.01022, §2.2, using the second mean value theorem for integrals. -/
theorem nonneg_at_max {t L α : ℝ} {f : ℝ → ℝ} (hL : 0 < L) (hα : α ∈ Ioo 0 1)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) (hm : ∀ r, f r ≤ f t) :
    0 ≤ caputo L α f t := by
  simp only [caputo, hα.2.ne, ↓reduceIte]
  exact mul_nonneg (inv_nonneg.2 (Real.Gamma_pos_of_pos (sub_pos.2 hα.2)).le)
    (window_max_nonneg hL hα.1 hf hm)

private theorem ae_history {T L α : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hL : 0 < L)
    (ha : α < 1) (hp : Function.Periodic f T) (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t, IntervalIntegrable (fun r ↦ (t - r) ^ (-α) * deriv f r) volume (t - L) t := by
  have hloc (a : ℝ) : ∀ᵐ t, t ∈ Ioc a (a + T) →
      IntervalIntegrable (fun r ↦ (t - r) ^ (-α) * deriv f r) volume (t - L) t := by
    apply (ae_restrict_iff' measurableSet_Ioc).mp
    filter_upwards [(integrable_rectangle (L := L) hT ha hp hf a).prod_right_ae] with t ht
    have hu := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).2 ht
    simpa using (hu.comp_sub_left t).symm
  have hall := (ae_all_iff.mpr fun n : ℤ ↦ hloc ((n : ℝ) * T - T))
  filter_upwards [hall] with t ht
  apply ht ⌈t / T⌉
  have hu := mul_le_mul_of_nonneg_right (Int.le_ceil (t / T)) hT.le
  have hl := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t / T)) hT
  rw [div_mul_cancel₀ _ hT.ne'] at hu
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hl
  exact ⟨by linarith, by linarith⟩

private theorem affine_sub_at {L α t : ℝ} {f g : ℝ → ℝ} (hα : α ≠ 1)
    (hf : AbsolutelyContinuousOnInterval f (t - L) t)
    (hg : AbsolutelyContinuousOnInterval g (t - L) t)
    (hfi : IntervalIntegrable (fun r ↦ (t - r) ^ (-α) * deriv f r) volume (t - L) t)
    (hgi : IntervalIntegrable (fun r ↦ (t - r) ^ (-α) * deriv g r) volume (t - L) t)
    (A B : ℝ) : caputo L α (fun r ↦ A * f r + B - g r) t =
      A * caputo L α f t - caputo L α g t := by
  simp only [caputo, hα, ↓reduceIte]
  have he : (∫ r in t - L..t, (t - r) ^ (-α) * deriv (fun v ↦ A * f v + B - g v) r) =
      ∫ r in t - L..t, A * ((t - r) ^ (-α) * deriv f r) - (t - r) ^ (-α) * deriv g r := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with r hfr hgr hr
    have hr' := uIoc_subset_uIcc hr
    have hd : HasDerivAt (fun v ↦ A * f v + B - g v) (A * deriv f r - deriv g r) r :=
      (((hfr hr').hasDerivAt.const_mul A).add_const B).sub (hgr hr').hasDerivAt
    rw [hd.deriv]
    ring
  rw [he, intervalIntegral.integral_sub (hfi.const_mul A) hgi, intervalIntegral.integral_const_mul]
  ring

/-- **Affine combinations on periodic histories.** Let `f,g : ℝ → ℝ` be absolutely continuous
on compact intervals and periodic of common period `T > 0`. For `L > 0`, `α < 1` and real `A,B`,
the sliding derivative of `A f + B − g` is `A` times the derivative of `f` minus that of `g`
almost everywhere. The fractional regime is `0 < α < 1`.

Sources: Derived here from Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §2.2 and (3)–(4). -/
theorem ae_affine_sub {T L α : ℝ} {f g : ℝ → ℝ} (hT : 0 < T) (hL : 0 < L) (ha : α < 1)
    (pf : Function.Periodic f T) (pg : Function.Periodic g T)
    (hf : ∀ a b, AbsolutelyContinuousOnInterval f a b)
    (hg : ∀ a b, AbsolutelyContinuousOnInterval g a b) (A B : ℝ) :
    ∀ᵐ t, caputo L α (fun r ↦ A * f r + B - g r) t =
      A * caputo L α f t - caputo L α g t := by
  filter_upwards [ae_history hT hL ha pf hf, ae_history hT hL ha pg hg] with t hfi hgi
  exact affine_sub_at ha.ne (hf _ _) (hg _ _) hfi hgi A B

/-- **No nonzero periodic relaxation.** Let `z : ℝ → ℝ` be locally absolutely continuous and
`T`-periodic, `T,L > 0`, `0 < α < 1`, and `k : ℝ → ℝ` bounded below almost everywhere by
`m > 0`. If the sliding derivative of `z` equals `−k(t)z(t)` almost everywhere, then `z = 0`
everywhere. No continuity of the coefficient is required.

Sources: Elgindy, Al Nuwairan and Ching, arXiv:2508.01022, §4, (4)–(5); the energy inequality
below is derived here using the sliding kernel. -/
theorem eq_zero_of_relaxation {T L α m : ℝ} {z k : ℝ → ℝ} (hT : 0 < T) (hL : 0 < L)
    (hα : α ∈ Ioo 0 1) (hm : 0 < m) (hk : ∀ᵐ t, m ≤ k t) (hp : Function.Periodic z T)
    (hz : ∀ a b, AbsolutelyContinuousOnInterval z a b)
    (he : ∀ᵐ t, caputo L α z t = -(k t * z t)) : ∀ t, z t = 0 := by
  let q := fun t ↦ z t * z t
  have pq : Function.Periodic q T := fun t ↦ by simp [q, hp t]
  have hq (a b : ℝ) : AbsolutelyContinuousOnInterval q a b := (hz a b).fun_mul (hz a b)
  have henergy : ∀ᵐ t, (2 * m) * q t ≤ -caputo L α q t := by
    filter_upwards [ae_history hT hL hα.2 hp hz, ae_history hT hL hα.2 pq hq, he, hk]
      with t hzi hqi hde hkt
    let A := 2 * z t
    let v := fun r ↦ A * z r + 0 - q r
    have hv (a b : ℝ) : AbsolutelyContinuousOnInterval v a b := by
      simpa [v] using ((hz a b).const_mul A).fun_sub (hq a b)
    have hmax : ∀ r, v r ≤ v t := by intro r; dsimp [v, A, q]; nlinarith [sq_nonneg (z r - z t)]
    have hpos := nonneg_at_max hL hα hv hmax
    change 0 ≤ caputo L α (fun r ↦ A * z r + 0 - q r) t at hpos
    rw [affine_sub_at hα.2.ne (hz _ _) (hq _ _) hzi hqi, hde] at hpos
    dsimp [q, A] at *
    nlinarith [mul_nonneg (sub_nonneg.2 hkt) (sq_nonneg (z t))]
  intro a
  have hab : a < a + T := by linarith
  obtain ⟨hqi, hzero⟩ := integral_period hT hL ⟨hα.1, hα.2.le⟩ pq hq a
  have hc := (hq a (a + T)).continuousOn
  have hh := intervalIntegral.integral_mono_ae hab.le (hc.intervalIntegrable.const_mul (2 * m))
    hqi.neg henergy
  change (∫ t in a..a + T, (2 * m) * q t) ≤ (∫ t in a..a + T, -caputo L α q t) at hh
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg, hzero, neg_zero] at hh
  by_contra hne
  have hpos : 0 < ∫ t in a..a + T, q t := intervalIntegral.integral_pos hab
    (uIcc_of_le hab.le ▸ hc) (fun t _ ↦ mul_self_nonneg _) ⟨a, ⟨le_rfl, hab.le⟩, by
      simpa [q, ← sq] using sq_pos_of_ne_zero hne⟩
  exact (not_lt_of_ge hh) (mul_pos (by positivity) hpos)

end SlidingMemoryCaputo
