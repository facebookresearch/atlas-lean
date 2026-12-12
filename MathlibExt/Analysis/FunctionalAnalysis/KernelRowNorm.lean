/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FunctionalAnalysis.KernelOperator
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Exact uniform norm and norm-attaining inputs for continuous kernels

The norm of the integral operator is the largest integral of the absolute value of a kernel
row. Continuous inputs of norm at most one can approach this row bound; attaining it requires
pointwise agreement with the sign of a maximizing row, up to a common sign.
-/

public section

open MathlibExt.Analysis.FunctionalAnalysis.KernelOperator
open MeasureTheory Set Filter
open scoped unitInterval BoundedContinuousFunction

namespace KernelRowNorm

private noncomputable abbrev mass (k : KernelType) (x : I) := ∫ t : I, |k (x, t)|

private theorem eval_row (k : KernelType) (f : KernelSpace) (x : I) :
    kernelOperator k f x = ∫ t : I, k (x, t) * f t := by
  rw [kernelOperator_apply, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc (kernelIntegrand k f x)]
  apply integral_congr_ae; exact ae_of_all _ fun t => by
    simp [kernelIntegrand, kernelExtend, projIcc_of_mem zero_le_one t.property]

private theorem row_cont (k : KernelType) (x : I) : Continuous (fun t : I => k (x, t)) :=
  k.continuous.comp (continuous_const.prodMk continuous_id)

private theorem integrable_cont {f : I → ℝ} (h : Continuous f) : Integrable f volume :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem mass_cont (k : KernelType) : Continuous (mass k) := by
  let l : KernelType := .ofNormedAddCommGroup (fun z => |k z|) k.continuous.abs ‖k‖ (fun z => by
    simpa only [Real.norm_eq_abs, abs_abs] using k.norm_coe_le_norm z)
  apply (kernelOperator l 1).continuous.congr
  intro x; rw [eval_row]; exact integral_congr_ae (ae_of_all _ fun t => by
    change |k (x, t)| * 1 = _; rw [mul_one])

private theorem point_bound (k : KernelType) (f : KernelSpace) (x : I) :
    |kernelOperator k f x| ≤ mass k x * ‖f‖ := by
  rw [eval_row, mass, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ ?_)
  · exact integrable_cont (((row_cont k x).mul f.continuous).abs)
  · exact integrable_cont ((row_cont k x).abs.mul continuous_const)
  · intro t; change |k (x, t) * f t| ≤ |k (x, t)| * ‖f‖
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm t) (abs_nonneg _)

/-- **Continuous unit-ball inputs approaching the absolute mass of a kernel row.**
For a continuous real kernel $k$ on the unit square write $(T_k f)(x)=\int_0^1k(x,t)f(t)\,dt$.
Given $x\in[0,1]$ and $\varepsilon>0$, there is a continuous $f$ with $\|f\|_\infty\le1$
such that $(T_kf)(x)\ge\int_0^1|k(x,t)|\,dt-\varepsilon$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.6, p. 18, poses the continuity and linearity of this operator, with the kernel arguments
in the opposite order. The approximation of each absolute row integral is derived here. -/
theorem exists_row_test (k : KernelType) (x : I) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : KernelSpace, ‖f‖ ≤ 1 ∧ (∫ t : I, |k (x, t)|) - ε ≤ kernelOperator k f x := by
  let a := fun t : I => k (x, t)
  have hd (t : I) : 0 < |a t| + ε := add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  let q := fun t : I => a t / (|a t| + ε)
  have hc : Continuous q := (row_cont k x).div ((row_cont k x).abs.add continuous_const)
    (fun t => (hd t).ne')
  have hu (t : I) : ‖q t‖ ≤ 1 := by
    change |a t / (|a t| + ε)| ≤ 1
    rw [abs_div, abs_of_pos (hd t), div_le_one (hd t)]; linarith
  let f : KernelSpace := .ofNormedAddCommGroup q hc 1 hu
  refine ⟨f, (BoundedContinuousFunction.norm_le zero_le_one).mpr hu, ?_⟩
  have H := integral_mono (integrable_cont (row_cont k x).abs)
    (integrable_cont (((row_cont k x).mul f.continuous).add continuous_const))
    (g := fun t : I => k (x, t) * f t + ε) (fun t => by
      change |a t| ≤ a t * (a t / (|a t| + ε)) + ε
      rw [← sub_le_iff_le_add, mul_div_assoc', le_div_iff₀ (hd t)]
      nlinarith [sq_abs (a t), sq_nonneg ε])
  have hint : Integrable (fun t : I => k (x, t) * f t) volume :=
    integrable_cont ((row_cont k x).mul f.continuous)
  rw [integral_add hint (integrable_const ε),
    integral_const, ← eval_row] at H
  exact sub_le_iff_le_add.mpr (by simpa using H)

/-- **Exact supremum norm of a continuous-kernel integral operator.**
For a continuous real kernel $k$ on $[0,1]^2$ the operator norm of
$(T_kf)(x)=\int_0^1k(x,t)f(t)\,dt$ in the supremum norm is the maximum over $x\in[0,1]$ of
$\int_0^1|k(x,t)|\,dt$. In particular, some row realizes this maximum.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.6, p. 18, asks for the kernel operator as a linear map of continuous functions. The exact
norm and the maximizing row are derived here. -/
theorem isGreatest_row_mass (k : KernelType) :
    IsGreatest (range (fun x : I => ∫ t : I, |k (x, t)|)) ‖kernelOperator k‖ := by
  have hr (x : I) : mass k x ≤ ‖kernelOperator k‖ := by
    apply le_of_forall_pos_le_add; intro ε hε
    obtain ⟨f, hf, h⟩ := exists_row_test k x hε
    have H := ((le_abs_self _).trans ((kernelOperator k f).norm_coe_le_norm x)).trans
      ((kernelOperator k).le_opNorm f)
    linarith [mul_le_of_le_one_right (norm_nonneg (kernelOperator k)) hf]
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (mass_cont k).continuousOn
  have hle : ‖kernelOperator k‖ ≤ mass k x := by
    apply (kernelOperator k).opNorm_le_bound (integral_nonneg (fun t => abs_nonneg _))
    intro f; refine (BoundedContinuousFunction.norm_le (mul_nonneg ?_ (norm_nonneg f))).mpr ?_
    · exact integral_nonneg fun _ => abs_nonneg _
    · intro y; exact (point_bound k f y).trans (mul_le_mul_of_nonneg_right (hx (mem_univ y))
        (norm_nonneg f))
  exact ⟨⟨x, le_antisymm (hr x) hle⟩, forall_mem_range.mpr hr⟩

private theorem open_pos : (volume : Measure I).IsOpenPosMeasure := by
  constructor; intro U ho hn
  obtain ⟨a, b, hab, hs⟩ := ho.exists_Ioo_subset hn
  have H : 0 < volume (Ioo a b) := by
    rw [unitInterval.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
  exact (H.trans_le (measure_mono hs)).ne'

/-- **When a continuous input realizes the kernel operator norm.**
For a real continuous kernel $k$ on the unit square and continuous $f$ with $\|f\|_\infty\le1$,
$\|T_k f\|_\infty=\|T_k\|$ if and only if there are a row $x$ of maximal absolute integral
$\int_0^1|k(x,t)|\,dt=\|T_k\|$ and a fixed real sign $s$, $|s|=1$, such that
$s\,k(x,t)f(t)=|k(x,t)|$ for every $t\in[0,1]$. No restriction on $f(t)$ is imposed by this
sign condition at zeros of the maximizing row.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.1, Exercise
8.1.6, p. 18, poses the kernel operator problem. The characterization of equality for inputs
of the unit ball is derived here. -/
theorem norm_eq_iff (k : KernelType) (f : KernelSpace) (hf : ‖f‖ ≤ 1) :
    ‖kernelOperator k f‖ = ‖kernelOperator k‖ ↔ ∃ (x : I) (s : ℝ), |s| = 1 ∧
      (∫ t : I, |k (x, t)|) = ‖kernelOperator k‖ ∧ ∀ t, s * (k (x, t) * f t) = |k (x, t)| := by
  let : (volume : Measure I).IsOpenPosMeasure := open_pos
  have hop := (kernelOperator k).le_opNorm f
  have hub := hop.trans (mul_le_of_le_one_right (norm_nonneg _) hf)
  have hrow := isGreatest_row_mass k
  have hr (x : I) := hrow.2 (mem_range_self x)
  have hsigned (x : I) (s : ℝ) (hs : |s| = 1) (t : I) : s * (k (x, t) * f t) ≤ |k (x, t)| := by
    apply (le_abs_self _).trans; rw [abs_mul, hs, one_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((f.norm_coe_le_norm t).trans hf)
  constructor
  · intro he
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (kernelOperator k f).continuous.abs.continuousOn
    have hval : |kernelOperator k f x| = ‖kernelOperator k‖ := by
      rw [← he]; exact le_antisymm ((kernelOperator k f).norm_coe_le_norm x)
        ((BoundedContinuousFunction.norm_le (abs_nonneg _)).mpr (fun y => hx (mem_univ y)))
    obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, |s| = 1 ∧ s * kernelOperator k f x = |kernelOperator k f x| := by
      rcases le_total 0 (kernelOperator k f x) with h | h
      · exact ⟨1, by norm_num, by simp [abs_of_nonneg h]⟩
      · exact ⟨-1, by norm_num, by simp [abs_of_nonpos h]⟩
    have hm : mass k x = ‖kernelOperator k‖ := le_antisymm (hr x) (by
      rw [← hval]; exact (point_bound k f x).trans (mul_le_of_le_one_right (integral_nonneg
        (fun t => abs_nonneg _)) hf))
    refine ⟨x, s, hs, hm, ?_⟩
    have H : (∫ t : I, s * (k (x, t) * f t)) = ∫ t : I, |k (x, t)| := by
      rw [integral_const_mul, ← eval_row, hsg, hval]; exact hm.symm
    have h1 := continuous_const.mul ((row_cont k x).mul f.continuous) (f := fun _ : I => s)
    have h2 := (row_cont k x).abs
    exact congrFun (Measure.eq_of_ae_eq ((integral_eq_iff_of_ae_le (integrable_cont h1)
      (integrable_cont h2) (ae_of_all _ (hsigned x s hs))).mp H) h1 h2)
  · rintro ⟨x, s, hs, hm, he⟩; refine le_antisymm hub ?_
    have H := integral_congr_ae (ae_of_all volume he)
    rw [integral_const_mul, ← eval_row, hm] at H
    have H' := congrArg abs H
    rw [abs_mul, hs, one_mul, abs_of_nonneg (norm_nonneg (kernelOperator k))] at H'
    exact H' ▸ (kernelOperator k f).norm_coe_le_norm x

end KernelRowNorm
