/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue

/-! # Fourier expansion of the disk Poisson kernel at radius less than one -/

public section

namespace AddCircle

open Complex MeasureTheory Filter
open MathlibExt.Analysis.Fourier.AddCircle.RiemannLebesgue
open scoped ComplexConjugate Topology

private theorem geometric_sum_eq_poisson {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w)⁻¹ + conj w * (1 - conj w)⁻¹ = (poissonKernel 0 w 1 : ℂ) := by
  have hn : 1 - w ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simp [← h] at hw)
  have hn' : 1 - conj w ≠ 0 := sub_ne_zero.mpr (fun h ↦ by
    have := congrArg norm h; simp at this; linarith)
  rw [poissonKernel_def]
  simp only [sub_zero, norm_one, one_pow, ofReal_div, ofReal_sub, ofReal_one, ofReal_pow,
    ← Complex.mul_conj', map_sub, map_one]
  field_simp; ring

/-- **Bilateral geometric series for the Poisson kernel.** If $0\le r<1$ and $|z|=1$, the
series over all integers with terms $r^{|n|}z^n$ sums unconditionally to the real number
$(1-r^2)/|1-rz|^2$, considered as complex. The term of index zero is one, also at $r=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, equation 11.13,
p. 345, and definition 11.14, p. 346, https://measure.axler.net/. -/
theorem hasSum_poissonKernel_circle {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (z : Circle) :
    HasSum (fun n : ℤ ↦ (r : ℂ) ^ n.natAbs * (z : ℂ) ^ n)
      (poissonKernel 0 ((r : ℂ) * z) 1 : ℂ) := by
  let w := (r : ℂ) * z
  have hw : ‖w‖ < 1 := by simpa [w, abs_of_nonneg hr] using hr'
  have hw' : ‖conj w‖ < 1 := by simpa using hw
  rw [← geometric_sum_eq_poisson hw]
  apply HasSum.of_nat_of_neg_add_one
  · simpa [w, mul_pow] using hasSum_geometric_of_norm_lt_one hw
  · have hs := (hasSum_geometric_of_norm_lt_one hw').mul_left (conj w)
    have hc : conj (z : ℂ) = (z : ℂ)⁻¹ := by rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    convert! hs using 1
    funext n
    change (r : ℂ) ^ (n + 1) * (z : ℂ) ^ (-(↑(n + 1 : ℕ) : ℤ)) = conj w * conj w ^ n
    rw [← pow_succ', zpow_neg, zpow_natCast]
    simp only [w, map_mul, conj_ofReal, hc, mul_pow, inv_pow]

/-- **Fourier coefficients of the disk Poisson kernel.** Write $e_n(x)=e^{2\pi i nx/T}$
on a circle of period $T>0$. For $0\le r<1$, the normalized Haar Fourier coefficient at
integer $n$ of $x\mapsto (1-r^2)/|1-r e_1(x)|^2$ equals $r^{|n|}$. At $r=0$, the
zeroth coefficient is one.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, equation 11.13,
p. 345, https://measure.axler.net/. The coefficient statement on any additive circle is
derived here from the displayed expansion on the unit circle. -/
theorem fourierCoeff_poissonKernel_circle {T r : ℝ} [Fact (0 < T)] (hr : 0 ≤ r) (hr' : r < 1) :
    fourierCoeff (fun x : AddCircle T ↦ (poissonKernel 0 ((r : ℂ) * toCircle x) 1 : ℂ)) =
      fun n : ℤ ↦ (r : ℂ) ^ n.natAbs := by
  apply fourierCoeff_eq_of_hasSum
  intro x
  simpa only [smul_eq_mul, fourier_apply, toCircle_zsmul, Circle.coe_zpow, mul_comm] using
    hasSum_poissonKernel_circle hr hr' (toCircle x)

/-- **Uniform convergence of the Abel means of an integrable circle function.** On the
circle of period $T>0$ with normalized Haar measure, let $f$ be complex integrable and fix
$0\le r<1$. The terms $r^{|n|}\widehat f(n)e^{2\pi i nx/T}$ are absolutely summable for
every $x$, and their finite subsums converge uniformly on the circle to a continuous sum.
Here the zeroth damping factor is one even if $r=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11A, definition
11.11 and the estimates following it, p. 345, https://measure.axler.net/. Axler states uniform
convergence of the partial sums on the unit circle. The formulation using all finite subsums on a
circle of arbitrary period is derived here. -/
theorem uniformly_convergent_abel_fourier {T r : ℝ} [Fact (0 < T)] (hr : 0 ≤ r) (hr' : r < 1)
    (f : Lp ℂ 1 (haarAddCircle (T := T))) :
    let term := fun (n : ℤ) (x : AddCircle T) ↦
      (r : ℂ) ^ n.natAbs * fourierCoeff f n * fourier n x
    (∀ x, Summable (fun n ↦ ‖term n x‖)) ∧
    TendstoUniformly (fun s : Finset ℤ ↦ fun x ↦ ∑ n ∈ s, term n x)
      (fun x ↦ ∑' n, term n x) atTop ∧
    Continuous (fun x ↦ ∑' n, term n x) := by
  dsimp only
  have hs : Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
    apply Summable.of_nat_of_neg <;> simpa using summable_geometric_of_lt_one hr hr'
  have hmajor := hs.mul_right (∫ x, ‖f x‖ ∂haarAddCircle)
  have hb (n : ℤ) (x : AddCircle T) :
      ‖(r : ℂ) ^ n.natAbs * fourierCoeff f n * fourier n x‖ ≤
        r ^ n.natAbs * ∫ y, ‖f y‖ ∂haarAddCircle := by
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
      fourier_apply, Circle.norm_coe, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_fourierCoeff_le_integral_norm n) (pow_nonneg hr _)
  exact ⟨fun x ↦ hmajor.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ hb n x),
    tendstoUniformly_tsum hmajor hb, continuous_tsum (fun n ↦ by fun_prop) hmajor hb⟩

end AddCircle
