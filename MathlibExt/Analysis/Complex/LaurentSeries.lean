/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.MeanValue
import MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable

/-!
# Laurent expansion on an annulus

The Laurent series of a holomorphic function on an open annulus can be constructed using
circle averages and Fourier series on concentric circles.

## Main definitions and results

* `laurentCoeff`: the Laurent coefficient computed by a circle average.
* `laurentCoeff_eq_circleIntegral`: the contour integral expression for this coefficient.
* `laurentCoeff_eq`: independence of the positive radius within the annulus of holomorphy.
* `hasSum_laurentCoeff`: unconditional summability of the resulting Laurent series to the function.
* `laurentExpansion`: existence of a Laurent expansion on the annulus.
-/

open Complex Metric Real Set
open MathlibExt.Analysis.Fourier.AddCircle.C1FourierSummable

namespace MathlibExt.Analysis.Complex.LaurentSeriesWanted

private abbrev annulus (c : ℂ) (r R : ℝ) := {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R}

private lemma isOpen_annulus (c : ℂ) (r R : ℝ) : IsOpen (annulus c r R) :=
  isOpen_Ioo.preimage (continuous_id.sub (continuous_const (y := c))).norm

/--
**Laurent coefficient by a circle average.** For any $f : \mathbb{C} \to \mathbb{C}$,
$c \in \mathbb{C}$, $s \in \mathbb{R}$ and $n \in \mathbb{Z}$, define the coefficient
$a_n(s)$ by

$$a_n(s) = \frac{1}{2\pi}\int_0^{2\pi}(se^{i\theta})^{-n} f(c+se^{i\theta})\,d\theta.$$

For $s \ne 0$ this is the angular average of $(w-c)^{-n}f(w)$ on $|w-c|=|s|$;
negative $s$ gives the same average as $|s|$. For $s=0$ the value is $0^{-n}f(c)$,
namely $f(c)$ if $n=0$ and $0$ otherwise, using $0^0=1$ and $0^k=0$ for nonzero
integer $k$. The integral is the totalized Lebesgue integral, equal to zero when the
integrand is not integrable. No regularity of $f$ is assumed.

Sources: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
ed. 1.6 (2025), Theorem 8.3.5, pp. 129–130,
[PDF §8.3](https://matthbeck.github.io/papers/complex.pdf#page=139),
for the classical positive-radius contour coefficient of a holomorphic function.
The angular-average definition for arbitrary $f$, including $s \le 0$ and the totalized
integral convention, is derived here from Mathlib's `circleAverage`, `circleAverage_zero`,
`circleAverage_abs_radius`, `circleAverage.integral_undef` and `circleAverage_eq_circleIntegral`.
-/
public noncomputable def laurentCoeff (f : ℂ → ℂ) (c : ℂ) (s : ℝ) (n : ℤ) : ℂ :=
  circleAverage (fun w ↦ (w - c) ^ (-n) * f w) c s

/--
**Contour expression for a Laurent coefficient.** Let $f : \mathbb{C} \to \mathbb{C}$,
$c \in \mathbb{C}$, $s \in \mathbb{R}$ with $s \ne 0$, and $n \in \mathbb{Z}$.
For the angular-average coefficient

$$a_n(s) = \frac{1}{2\pi}\int_0^{2\pi}(se^{i\theta})^{-n} f(c+se^{i\theta})\,d\theta,$$

we have

$$a_n(s) = \frac{1}{2\pi i}\oint_{|w-c|=|s|}\frac{f(w)}{(w-c)^{n+1}}\,dw.$$

The contour is parametrized by $w=c+se^{i\theta}$, $0 \le \theta \le 2\pi$,
and is traversed once counterclockwise even for $s<0$. Neither holomorphy nor continuity
nor integrability of $f$ is assumed; the integrals are totalized to zero for nonintegrable
integrands. This identity is a change from the angular average to a contour integral.

Sources: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
ed. 1.6 (2025), Theorem 8.3.5, pp. 129–130,
[PDF §8.3](https://matthbeck.github.io/papers/complex.pdf#page=139),
for the contour coefficient on a positive circle in an annulus of holomorphy.
The identity without regularity hypotheses and for negative $s$ is derived here using
Mathlib's `circleAverage_eq_circleIntegral`, which only requires $s \ne 0$.
-/
public theorem laurentCoeff_eq_circleIntegral (f : ℂ → ℂ) (c : ℂ) {s : ℝ} (hs : s ≠ 0)
    (n : ℤ) :
    laurentCoeff f c s n =
      (2 * π * I)⁻¹ * (∮ w in C(c, s), (w - c)⁻¹ * (w - c) ^ (-n) * f w) := by
  simpa only [laurentCoeff, smul_eq_mul, mul_assoc] using
    (circleAverage_eq_circleIntegral (c := c) (f := fun w ↦ (w - c) ^ (-n) * f w) hs)

/--
**Radius independence of Laurent coefficients.** Let $c \in \mathbb{C}$ and
$r,R \in \mathbb{R}$, and let $f : \mathbb{C} \to \mathbb{C}$ be holomorphic on
$A=\{w\in\mathbb{C}:r<|w-c|<R\}$. Suppose $s,t \in \mathbb{R}$ satisfy
$\max(r,0)<s<R$ and $\max(r,0)<t<R$. For $u \in \{s,t\}$ and $n \in \mathbb{Z}$, write

$$a_n(u)=\frac{1}{2\pi}\int_0^{2\pi}(ue^{i\theta})^{-n}f(c+ue^{i\theta})\,d\theta.$$

Then $a_n(s)=a_n(t)$ for every $n \in \mathbb{Z}$. Both radii are strictly positive and lie
strictly within the radial bounds of $A$. If $r<0$, the hypotheses on the radii force
$R>0$ and $A$ is the open disk $|w-c|<R$, including its center.

Sources: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
ed. 1.6 (2025), Theorem 8.3.5 and its proof, pp. 129–131
[PDF, §8.3](https://matthbeck.github.io/papers/complex.pdf#page=139),
for the classical annulus and contour coefficients.
The angular-average form and the case $r<0$ are derived here.
-/
public theorem laurentCoeff_eq {f : ℂ → ℂ} {c : ℂ} {r R s t : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R})
    (hs : s ∈ Ioo (max r 0) R) (ht : t ∈ Ioo (max r 0) R) (n : ℤ) :
    laurentCoeff f c s n = laurentCoeff f c t n := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge hst)).symm
  have hs₀ := (le_max_right r 0).trans_lt hs.1
  have ht₀ := hs₀.trans_le hst
  have hd (w : ℂ) (hw : w ∈ closedBall c t \ ball c s) :
      DifferentiableAt ℂ (fun w ↦ (w - c) ^ (-n) * f w) w := by
    have hsw : s ≤ ‖w - c‖ := by simpa [mem_ball, dist_eq_norm] using hw.2
    have hwt : ‖w - c‖ ≤ t := by simpa [mem_closedBall, dist_eq_norm] using hw.1
    have hwA : w ∈ annulus c r R :=
      ⟨((le_max_left r 0).trans_lt hs.1).trans_le hsw, hwt.trans_lt ht.2⟩
    exact ((differentiableAt_id.sub_const c).zpow
      (Or.inl (norm_pos_iff.mp (hs₀.trans_le hsw)))).mul
      (hf.differentiableAt ((isOpen_annulus c r R).mem_nhds hwA))
  rw [laurentCoeff, laurentCoeff, circleAverage_eq_circleIntegral hs₀.ne',
    circleAverage_eq_circleIntegral ht₀.ne']
  congr 1
  exact (circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    hs₀ hst countable_empty (fun w hw ↦ (hd w hw).continuousAt.continuousWithinAt)
    fun w hw ↦ hd w ⟨ball_subset_closedBall hw.1.1,
      fun h ↦ hw.1.2 (ball_subset_closedBall h)⟩).symm

private lemma fourier_two_pi (n : ℤ) (θ : ℝ) :
    fourier n (θ : AddCircle (2 * π)) = exp (θ * I) ^ n := by
  rw [fourier_coe_apply, ← exp_int_mul, ofReal_mul, ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

private lemma fourierCoeff_circle (f : ℂ → ℂ) (c : ℂ) {s : ℝ} (hs : 0 < s) (n : ℤ) :
    fourierCoeffOn two_pi_pos (f ∘ circleMap c s) n = (s : ℂ) ^ n * laurentCoeff f c s n := by
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [fourierCoeffOn_eq_integral, sub_zero, laurentCoeff, circleAverage]
  simp only [one_div, smul_eq_mul, real_smul]
  rw [mul_left_comm ((s : ℂ) ^ n)]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only [Function.comp_apply]
  rw [fourier_two_pi, circleMap_sub_center, circleMap_zero, mul_zpow, zpow_neg (s : ℂ)]
  simp [← mul_assoc, zpow_ne_zero n hs']

private lemma hasSum_circle {f : ℂ → ℂ} {c : ℂ} {r R s : ℝ}
    (hf : DifferentiableOn ℂ f (annulus c r R)) (hs : s ∈ Ioo (max r 0) R)
    {z : ℂ} (hz : ‖z - c‖ = s) :
    HasSum (fun n : ℤ ↦ laurentCoeff f c s n * (z - c) ^ n) (f z) := by
  have hs₀ := (le_max_right r 0).trans_lt hs.1
  have hmem (θ : ℝ) : circleMap c s θ ∈ annulus c r R := by
    simpa [annulus, abs_of_pos hs₀] using And.intro ((le_max_left r 0).trans_lt hs.1) hs.2
  have himage : z ∈ circleMap c s '' Ioc 0 (2 * π) := by
    simpa [image_circleMap_Ioc, mem_sphere, dist_eq_norm, abs_of_pos hs₀] using hz
  obtain ⟨θ, hθ, rfl⟩ := himage
  have hopen := isOpen_annulus c r R
  have hd (x : ℝ) := (hf.differentiableAt (hopen.mem_nhds (hmem x))).hasDerivAt.scomp x
    (hasDerivAt_circleMap c s x)
  have hcont := (hf.deriv hopen).continuousOn.comp_continuous (continuous_circleMap c s) hmem
  have : Fact (0 < 2 * π) := ⟨two_pi_pos⟩
  have hsum := hasSum_fourier_series_of_hasDerivAt_apply two_pi_pos
    ((periodic_circleMap c s).comp f)
    (hf.continuousOn.comp_continuous (continuous_circleMap c s) hmem) hd
    (((continuous_circleMap 0 s).mul continuous_const).smul hcont) hθ
  apply hsum.congr_fun
  intro n
  rw [fourierCoeff_circle _ _ hs₀, fourier_two_pi, circleMap_sub_center, circleMap_zero, mul_zpow]
  simp only [smul_eq_mul]
  ring

/--
**Summation of the Laurent series with circle-average coefficients.** Let $c \in \mathbb{C}$,
$r,R \in \mathbb{R}$, and $f : \mathbb{C} \to \mathbb{C}$ be holomorphic on
$A=\{w\in\mathbb{C}:r<|w-c|<R\}$. Fix $s \in \mathbb{R}$ with $\max(r,0)<s<R$.
For each $n \in \mathbb{Z}$ set

$$a_n(s)=\frac{1}{2\pi}\int_0^{2\pi}(se^{i\theta})^{-n}f(c+se^{i\theta})\,d\theta.$$

For every $z \in A$ (that is, $r<|z-c|<R$), the series

$$\sum_{n\in\mathbb{Z}}a_n(s)(z-c)^n=f(z)$$

is unconditionally summable with the indicated sum: the net of sums over finite subsets of
$\mathbb{Z}$ ordered by inclusion converges to $f(z)$. If $r<0$, then $A$ is an open disk
containing $c$;
the statement includes $z=c$. With the conventions $0^0=1$ and $0^n=0$ for every
nonzero integer $n$ (including negative $n$), the series at $c$ has only the constant
term contributing, and $a_0(s)=f(c)$.

Sources: M. Beck, G. Marchesi, D. Pixton and L. Sabalka, *A First Course in Complex Analysis*,
ed. 1.6 (2025), Theorem 8.3.5 and its proof, pp. 129–131
[PDF, §8.3](https://matthbeck.github.io/papers/complex.pdf#page=139),
for the classical expansion by a bilateral series.
The angular-average form, unconditional summation over $\mathbb{Z}$, and the case $r<0$
including the value at $z=c$ with totalized integer powers are derived here.
-/
public theorem hasSum_laurentCoeff {c z : ℂ} {r R s : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R})
    (hs : s ∈ Ioo (max r 0) R)
    (hz : z ∈ {w : ℂ | r < ‖w - c‖ ∧ ‖w - c‖ < R}) :
    HasSum (fun n : ℤ ↦ laurentCoeff f c s n * (z - c) ^ n) (f z) := by
  by_cases hzc : z = c
  · subst z
    have hr : r < 0 := by simpa using hz.1
    have hs₀ := (le_max_right r 0).trans_lt hs.1
    have hball : closedBall c |s| ⊆ annulus c r R := by
      intro w hw
      refine ⟨hr.trans_le (norm_nonneg _), lt_of_le_of_lt ?_ hs.2⟩
      simpa [mem_closedBall, dist_eq_norm, abs_of_pos hs₀] using hw
    have hmean := ((hf.mono hball).mono closure_ball_subset_closedBall).diffContOnCl.circleAverage
    have hzero : laurentCoeff f c s 0 = f c := by simpa [laurentCoeff] using hmean
    simpa [hzero] using (hasSum_single (f := fun n : ℤ ↦ laurentCoeff f c s n * (c - c) ^ n) 0
      (fun n hn ↦ by simp [zero_zpow _ hn]))
  · have ht : ‖z - c‖ ∈ Ioo (max r 0) R :=
      ⟨max_lt hz.1 (norm_pos_iff.mpr (sub_ne_zero.mpr hzc)), hz.2⟩
    exact (hasSum_circle hf ht rfl).congr_fun fun n ↦ by rw [laurentCoeff_eq hf ht hs]

/--
**Laurent expansion on an annulus.** Let $c \in \mathbb{C}$, let $r$ and $R$ be real numbers, and
let $f : \mathbb{C} \to \mathbb{C}$ be holomorphic on the annulus
$A = \{z \in \mathbb{C} : r < |z - c| < R\}$. Then there are coefficients $a_n \in \mathbb{C}$
for $n \in \mathbb{Z}$ such that for every $z \in A$ the series
$\sum_{n \in \mathbb{Z}} a_n (z - c)^n$ is unconditionally summable with sum $f(z)$. Here
$0^n = 0$ for $n < 0$, which matters only at $z = c$ when $r < 0$.

Sources: Mathlib `docs/undergrad.yaml`, section "Functions on one complex variable",
entry "Laurent series"; L. V. Ahlfors, Complex Analysis, 3rd ed.,
Ch. 5, §1.3 (the Laurent series).
-/
public theorem laurentExpansion
    {c : ℂ} {r R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R}) :
    ∃ a : ℤ → ℂ, ∀ z ∈ {z : ℂ | r < ‖z - c‖ ∧ ‖z - c‖ < R},
      HasSum (fun n : ℤ => a n * (z - c) ^ n) (f z) := by
  by_cases h : max r 0 < R
  · obtain ⟨s, hs⟩ := exists_between h
    exact ⟨laurentCoeff f c s, fun _ hz ↦ hasSum_laurentCoeff hf hs hz⟩
  · refine ⟨0, fun z hz ↦ (h ?_).elim⟩
    exact max_lt (hz.1.trans hz.2) ((norm_nonneg _).trans_lt hz.2)

end MathlibExt.Analysis.Complex.LaurentSeriesWanted
