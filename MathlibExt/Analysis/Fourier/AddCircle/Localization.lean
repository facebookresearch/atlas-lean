/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.AddCircle.CesaroMean
import MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue
import Mathlib.Algebra.BigOperators.Group.Finset.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Localization of symmetric Fourier sums on the circle

After division by the difference of the first characters at two points, a symmetric Fourier
sum reduces to a difference of two endpoint frequencies. Their coefficients tend to zero.
-/

public section

namespace AddCircle

open MeasureTheory Filter Set Finset
open MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue
open scoped Topology

variable {T : ℝ} [Fact (0 < T)]

private theorem sum_differences (u : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc (-(N : ℤ)) (N : ℤ), (u (n - 1) - u n) = u (-N - 1) - u N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, sum_Icc_succ_eq_add_endpoints, ih]
    simp only [add_sub_cancel_right, neg_add_rev]
    ring_nf

private theorem coeff_diff {f g : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (n : ℤ) :
    fourierCoeff (f - g) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [fourierCoeff, Pi.sub_apply, smul_sub,
    integral_sub (hf.fourier_smul _) (hg.fourier_smul _)]

private theorem partial_const (c : ℂ) (N : ℕ) (x : AddCircle T) :
    partialFourierSum (fun _ ↦ c) N x = c := by
  classical
  simp [partialFourierSum, fourierCoeff_const, Pi.single_apply, Finset.sum_ite_eq',
    ite_mul, smul_eq_mul]

private theorem partial_sub {f g : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (hg : Integrable g haarAddCircle) (N : ℕ) (x : AddCircle T) :
    partialFourierSum (f - g) N x = partialFourierSum f N x - partialFourierSum g N x := by
  simp only [partialFourierSum, coeff_diff hf hg, sub_smul, sum_sub_distrib]

private theorem tendsto_partial_divisor_mul {u : AddCircle T → ℂ} (hu : Integrable u haarAddCircle)
    (x : AddCircle T) : Tendsto (fun N ↦ partialFourierSum
      (fun y ↦ (fourier 1 y - fourier 1 x) * u y) N x) atTop (𝓝 0) := by
  let a := fun n : ℤ ↦ fourierCoeff u n * fourier n x
  have coeff (n : ℤ) : fourierCoeff (fun y ↦ (fourier 1 y - fourier 1 x) * u y) n =
      fourierCoeff u (n - 1) - fourier 1 x * fourierCoeff u n := by
    have h1 : Integrable (fun y ↦ fourier 1 y * u y) haarAddCircle := hu.fourier_smul 1
    change fourierCoeff _ n = _
    simp_rw [sub_mul]
    rw [show (fun y ↦ fourier 1 y * u y - fourier 1 x * u y) =
      (fun y ↦ fourier 1 y * u y) - (fun y ↦ fourier 1 x * u y) from rfl,
      coeff_diff h1 (hu.const_mul _), fourierCoeff.const_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    simp only [smul_eq_mul, show -(n - 1) = -n + 1 by omega, fourier_add]
    ring
  have eqn (N : ℕ) : partialFourierSum (fun y ↦ (fourier 1 y - fourier 1 x) * u y) N x =
      fourier 1 x * (a (-(N : ℤ) - 1) - a N) := by
    rw [partialFourierSum, ← sum_differences a N, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have he : fourier n x = fourier 1 x * fourier (n - 1) x := by rw [← fourier_add]; congr 2; omega
    rw [coeff, smul_eq_mul]
    simp only [a]
    linear_combination (fourierCoeff u (n - 1)) * he
  have ha : Tendsto a cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [a, norm_mul] using (tendsto_fourierCoeff_cofinite hu).norm
  have hi (i : ℕ → ℤ) (hinj : Function.Injective i) : Tendsto (fun N ↦ a (i N)) atTop (𝓝 0) :=
    ha.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
  have hL := hi (fun N : ℕ ↦ -(N : ℤ) - 1) (by
    intro a b h
    change -(a : ℤ) - 1 = -(b : ℤ) - 1 at h
    omega)
  have hR := hi (fun N : ℕ ↦ (N : ℤ)) Nat.cast_injective
  simp_rw [eqn]
  simpa using (hL.sub hR).const_mul (fourier 1 x)

private theorem first_inj : Function.Injective (fun x : AddCircle T ↦ (fourier 1 x : ℂ)) := by
  intro x y h
  apply injective_toCircle (Fact.out : 0 < T).ne'
  exact Subtype.ext (by simpa only [fourier_one] using h)

/-- **Pointwise Fourier convergence from an integrable divided difference.** On the circle
$G=\mathbb R/T\mathbb Z$ with $T>0$ and Haar probability, let $f:G\to\mathbb C$ be integrable.
Write $e_n(t)=\exp(2\pi i nt/T)$. Fix $x\in G$. If $(f(y)-f(x))/(e_1(y)-e_1(x))$ is integrable
as a function of $y$ (with value zero when the denominator vanishes), then the Fourier sums
$\sum_{|n|\le N}\widehat f(n)e_n(x)$ tend to $f(x)$ as $N\to\infty$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Theorem 11.8.10 and its proof,
pp. 202–203, https://www.jirka.org/ra/. The source assumes period $2\pi$, Riemann integrability
and a local Lipschitz bound at $x$; the integrable divided-difference criterion is derived here. -/
theorem tendsto_partialFourierSum_of_integrable_dividedDifference {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (x : AddCircle T)
    (hu : Integrable (fun y ↦ (f y - f x) / (fourier 1 y - fourier 1 x)) haarAddCircle) :
    Tendsto (fun N ↦ partialFourierSum f N x) atTop (𝓝 (f x)) := by
  let u := fun y ↦ (f y - f x) / (fourier 1 y - fourier 1 x)
  have eqn : (fun y ↦ (fourier 1 y - fourier 1 x) * u y) = f - (fun _ ↦ f x) := by
    funext y
    by_cases hy : y = x
    · simp [hy]
    · have hn := sub_ne_zero.mpr (first_inj.ne hy)
      change (fourier 1 y - fourier 1 x) * ((f y - f x) / (fourier 1 y - fourier 1 x)) = f y - f x
      field_simp
  have h := tendsto_partial_divisor_mul hu x
  change Tendsto (fun N ↦ partialFourierSum
    (fun y ↦ (fourier 1 y - fourier 1 x) * u y) N x) _ _ at h
  simp_rw [eqn, partial_sub hf (integrable_const _), partial_const] at h
  simpa using h.add_const (f x)

private theorem integrable_dividedDifference_of_locally_zero {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) {x : AddCircle T} (hlocal : f =ᶠ[𝓝 x] 0) :
    Integrable (fun y ↦ (f y - f x) / (fourier 1 y - fourier 1 x)) haarAddCircle := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hlocal
  have hv (y : AddCircle T) (hy : y ∈ U) : f y = 0 := hU hy
  have hd (y : AddCircle T) (hy : y ∈ Uᶜ) : fourier 1 y - fourier 1 x ≠ 0 :=
    sub_ne_zero.mpr (first_inj.ne (fun h ↦ hy (h ▸ hx)))
  let D (y : AddCircle T) := (fourier 1 y - fourier 1 x)⁻¹
  have hdcont : ContinuousOn D Uᶜ :=
    ((fourier 1).continuous.sub continuous_const).continuousOn.inv₀ hd
  obtain ⟨C, hC⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn hdcont
  have hD : Measurable D := ((fourier 1).continuous.measurable.sub measurable_const).inv
  have hi := hf.mul_bdd (c := max 0 C) (hD.indicator ho.measurableSet.compl).aestronglyMeasurable
    (.of_forall fun y ↦ by
      by_cases hy : y ∈ Uᶜ
      · simpa [hy] using (hC y hy).trans (le_max_right 0 C)
      · simp [hy])
  refine hi.congr (.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ U
  · simp [hy, hv y hy, hv x hx]
  · simp [hy, hv x hx, D, div_eq_mul_inv]

/-- **Fourier sums tend to zero where the input vanishes locally.**
Let $f$ be a Haar-integrable
complex function on a circle of positive period. If $f$ vanishes on a neighborhood of $x$,
the symmetric Fourier partial sums of $f$ evaluated at $x$ tend to zero; no regularity away
from that neighborhood is assumed beyond integrability.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Corollary 11.8.12, p. 203,
https://www.jirka.org/ra/. Lebl assumes period $2\pi$ and Riemann integrability. The
Haar-integrable form for arbitrary period is derived here. -/
theorem tendsto_partialFourierSum_of_locally_zero {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) {x : AddCircle T} (h : f =ᶠ[𝓝 x] 0) :
    Tendsto (fun N ↦ partialFourierSum f N x) atTop (𝓝 0) := by
  have hx : f x = 0 := h.self_of_nhds
  rw [← hx]
  exact tendsto_partialFourierSum_of_integrable_dividedDifference hf x
    (integrable_dividedDifference_of_locally_zero hf h)

/-- **Localization of Fourier sums on the circle.** If two complex integrable functions $f,g$
on the circle of period $T>0$ agree throughout a neighborhood of $x$, the difference of their
symmetric Fourier sums at $x$ tends to zero. The coefficients are computed with Haar probability.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Corollary 11.8.12 and its following
paragraph, p. 203, https://www.jirka.org/ra/. The statement about the difference of partial
sums for Haar-integrable inputs and arbitrary period is derived here. -/
theorem tendsto_partialFourierSum_sub_of_eventuallyEq {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) {x : AddCircle T}
    (h : f =ᶠ[𝓝 x] g) : Tendsto (fun N ↦ partialFourierSum f N x - partialFourierSum g N x)
      atTop (𝓝 0) := by
  simp_rw [← partial_sub hf hg]
  exact tendsto_partialFourierSum_of_locally_zero (hf.sub hg) (h.mono fun _ h' ↦ sub_eq_zero.mpr h')

private theorem abs_le_period_mul_chord (x : AddCircle T) {t : ℝ} (ht : |t| ≤ T / 2) :
    |t| ≤ T * ‖fourier 1 (x + (t : AddCircle T)) - fourier 1 x‖ := by
  have hT : 0 < T := Fact.out
  have hf : fourier 1 (x + (t : AddCircle T)) = fourier 1 x * fourier 1 (t : AddCircle T) := by
    simp only [fourier_one, toCircle_add, Circle.coe_mul]
  rw [hf, ← mul_sub_one, norm_mul, fourier_one, Circle.norm_coe, one_mul, fourier_coe_apply]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) * t / T =
      Complex.I * ((2 * (Real.pi * t / T) : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : 0 < (2 : ℝ)), mul_div_cancel_left₀ _ two_ne_zero]
  have harg : |Real.pi * t / T| = Real.pi * |t| / T := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT]
  have hhalf : |Real.pi * t / T| ≤ Real.pi / 2 := by
    rw [harg, div_le_iff₀ hT]
    linarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]
  have hsin := Real.mul_abs_le_abs_sin hhalf
  rw [harg, show 2 / Real.pi * (Real.pi * |t| / T) = 2 * |t| / T by
    field_simp] at hsin
  have h := (div_le_iff₀ hT).mp hsin
  nlinarith [abs_nonneg t]

/-- **Pointwise Fourier convergence under a local Lipschitz bound.** Let $f$ be integrable on the
circle of period $T>0$ with normalized Haar measure and fix $x$ on that circle. Suppose there are
$\delta>0$ and a real $M$ such that $|f(x+t)-f(x)|\le M|t|$ for every real $t$ with
$|t|<\delta$, interpreting addition modulo $T$. Then the symmetric Fourier partial sums of $f$
at $x$ converge to $f(x)$. The bound itself forces $M\ge0$ by taking $t=\delta/2$.

Source: Jiří Lebl, *Basic Analysis II*, v6.3, §11.8, Theorem 11.8.10, p. 202,
https://www.jirka.org/ra/. Lebl assumes period $2\pi$ and Riemann integrability;
the arbitrary positive period and Haar-integrability formulation is derived here. -/
theorem tendsto_partialFourierSum_of_local_lipschitz {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (x : AddCircle T) {δ M : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| < δ → ‖f (x + (t : AddCircle T)) - f x‖ ≤ M * |t|) :
    Tendsto (fun N ↦ partialFourierSum f N x) atTop (𝓝 (f x)) := by
  have hδ₂ : 0 < δ / 2 := half_pos hδ
  have hhalf := h (δ / 2) (by rw [abs_of_pos hδ₂]; exact half_lt_self hδ)
  rw [abs_of_pos hδ₂] at hhalf
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hhalf) hδ₂
  apply tendsto_partialFourierSum_of_integrable_dividedDifference hf x
  have hT : 0 < T := Fact.out
  let U := (fun t : ℝ ↦ x + (t : AddCircle T)) '' Metric.ball 0 (min δ (T / 2))
  have hopen : IsOpenMap (fun t : ℝ ↦ x + (t : AddCircle T)) :=
    (Homeomorph.addLeft x).isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have ho : IsOpen U := hopen _ Metric.isOpen_ball
  have hx : x ∈ U := ⟨0, Metric.mem_ball_self (lt_min hδ (half_pos hT)), by simp⟩
  let d (y : AddCircle T) := fourier 1 y - fourier 1 x
  have hd : Continuous d := (fourier 1).continuous.sub continuous_const
  have hi : ContinuousOn (fun y ↦ (d y)⁻¹) Uᶜ := hd.continuousOn.inv₀ fun y hy ↦
    sub_ne_zero.mpr (first_inj.ne fun he ↦ hy (he ▸ hx))
  obtain ⟨C, hC⟩ := ho.isClosed_compl.isCompact.exists_bound_of_continuousOn hi
  have habs := (hf.sub (integrable_const (f x))).norm.const_mul |C|
  apply ((integrable_const (M * T)).add habs).mono'
  · exact (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).div₀ hd.aestronglyMeasurable
  · filter_upwards with y
    change ‖(f y - f x) / d y‖ ≤ M * T + |C| * ‖f y - f x‖
    by_cases hy : y ∈ U
    · obtain ⟨t, ht, rfl⟩ := hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ht
      rw [norm_div]
      apply le_add_of_le_of_nonneg _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      by_cases he : d (x + t) = 0
      · simp [he, mul_nonneg hM hT.le]
      · apply (div_le_iff₀ (norm_pos_iff.mpr he)).mpr
        calc
          _ ≤ M * |t| := h t ht.1
          _ ≤ M * (T * ‖d (x + t)‖) :=
            mul_le_mul_of_nonneg_left (abs_le_period_mul_chord x ht.2.le) hM
          _ = _ := mul_assoc .. |>.symm
    · have hbound := (hC y hy).trans (le_abs_self C)
      rw [div_eq_mul_inv, norm_mul]
      linarith [mul_le_mul_of_nonneg_left hbound (norm_nonneg (f y - f x)), mul_nonneg hM hT.le,
        mul_comm |C| ‖f y - f x‖]

end AddCircle
