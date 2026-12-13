/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith

/-!
# Prescribing moments with moving smooth functions

A finite list of signed moments can be realized inside any open subinterval of the unit
interval. Allowing the support to move towards zero permits entirely unrelated moment data
at successive indices despite eventual local vanishing at each point.
-/

public section

open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff

namespace MathlibExt.MomentRealization

/-- **Smooth functions in an arbitrary subinterval can realize any finite list of moments.**
For $0\le a<b\le 1$, an integer $N\ge0$ and any real data $v_k$, there is a smooth real
function whose closed support lies in $(a,b)$ and whose moments $\int_0^1 x^k f(x)\,dx$
equal $v_k$ for every $0\le k<N$.

Source: proved here. -/
theorem exists_smooth_prescribed_moments {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (N : ℕ) (v : ℕ → ℝ) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo a b ∧
      ∀ k < N, (∫ x in (0 : ℝ)..1, x ^ k * f x) = v k := by
  let c := (a + b) / 2
  let φ : ContDiffBump c := ⟨(b-a)/8, (b-a)/4, by linarith, by linarith⟩
  let ψ := φ.normed volume
  have hs : tsupport ψ ⊆ Ioo a b := by
    rw [show tsupport ψ = closedBall c ((b-a)/4) from φ.tsupport_normed_eq]
    intro x hx; rw [mem_closedBall, Real.dist_eq] at hx
    obtain ⟨h₁, h₂⟩ := abs_le.mp hx; dsimp [c] at h₁ h₂; constructor <;> linarith
  have smooth : ContDiff ℝ ∞ ψ := φ.contDiff_normed
  have mass : (∫ x in (0 : ℝ)..1, ψ x) = 1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · exact φ.integral_normed
    · exact fun x hx ↦ ⟨lt_of_le_of_lt ha (hs (subset_closure hx)).1,
        (hs (subset_closure hx)).2.le.trans hb⟩
  induction N generalizing v with
  | zero => exact ⟨0, contDiff_const, by simp, by simp⟩
  | succ N ih =>
    let w (k : ℕ) := (v 0 * (∫ x in (0 : ℝ)..1, x ^ (k+1) * ψ x) - v (k+1)) / (k+1 : ℝ)
    obtain ⟨g, hg, hgs, hgw⟩ := ih w
    have dg := (contDiff_infty_iff_deriv.mp hg).2
    have h0 : g 0 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.mpr ha) (hgs h).1
    have h1 : g 1 = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (not_lt.mpr hb) (hgs h).2
    have diff (x : ℝ) := ((contDiff_infty_iff_deriv.mp hg).1 x).hasDerivAt
    refine ⟨fun x ↦ v 0 * ψ x + deriv g x, (contDiff_const.mul smooth).add dg,
      (tsupport_add _ _).trans (union_subset (tsupport_mul_subset_right.trans hs)
        (tsupport_deriv_subset.trans hgs)), ?_⟩
    intro k hk
    have U : Continuous (fun x : ℝ ↦ x ^ k * ψ x) := (continuous_id.pow _).mul smooth.continuous
    have V : Continuous (fun x : ℝ ↦ x ^ k * deriv g x) := (continuous_id.pow _).mul dg.continuous
    simp_rw [mul_add, show ∀ x : ℝ, x ^ k * (v 0 * ψ x) = v 0 * (x ^ k * ψ x) by intro; ring]
    rw [intervalIntegral.integral_add ((U.const_mul _).intervalIntegrable _ _)
      (V.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
    cases k with
    | zero =>
      simp only [pow_zero, one_mul, mass, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ diff x)
        (dg.continuous.intervalIntegrable _ _), h1, h0]; ring
    | succ k =>
      have dp (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ (k+1)) ((k+1 : ℝ) * x ^ k) x := by
        simpa using hasDerivAt_pow (k+1) x
      have C : Continuous (fun x : ℝ ↦ (k+1 : ℝ) * x ^ k) := by fun_prop
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ ↦ dp x) (fun x _ ↦ diff x)
        (C.intervalIntegrable _ _) (dg.continuous.intervalIntegrable _ _), h1, h0]
      simp_rw [mul_assoc (k+1 : ℝ)]
      rw [intervalIntegral.integral_const_mul, hgw k (by omega)]
      dsimp [w]; field_simp; ring

/-- **Eventually vanishing smooth sequences can have prescribed finite moment rows.**
For any natural cutoffs $N_n$ and real data $v_{n,k}$ there are smooth functions $f_n$ with
closed support inside $(0,1/(n+1))$ realizing $\int_0^1 x^k f_n(x)\,dx=v_{n,k}$ whenever
$k<N_n$. For each real $x$, every sufficiently late $f_n$ vanishes on a neighborhood of $x$;
that neighborhood may depend on $n$.

Source: a generalization of the two prescribed patterns for the zeroth moment posed in Jiří
Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.12, p. 244, https://www.jirka.org/ra/.
Higher moments, arbitrary rows and eventual neighborhood vanishing are proved here. -/
theorem exists_eventually_vanishing_prescribed_moments (N : ℕ → ℕ) (v : ℕ → ℕ → ℝ) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, tsupport (f n) ⊆ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ∧
      (∀ x : ℝ, ∀ᶠ n in atTop, f n =ᶠ[𝓝 x] 0) ∧
      ∀ n k, k < N n → (∫ x in (0 : ℝ)..1, x ^ k * f n x) = v n k := by
  have h (n : ℕ) := exists_smooth_prescribed_moments (a := 0) (b := 1 / ((n : ℝ)+1)) le_rfl
    (by positivity) (by
      apply div_le_one_of_le₀
      · linarith [Nat.cast_nonneg (α := ℝ) n]
      · positivity) (N n) (v n)
  choose f hf hs hm using h
  refine ⟨f, hf, hs, ?_, hm⟩
  intro x
  by_cases hx : 0 < x
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hx]
      with n hn
    exact notMem_tsupport_iff_eventuallyEq.mp fun h ↦ (hs n h).2.not_gt hn
  · exact .of_forall fun n ↦ notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hs n h).1

open scoped Polynomial

/-- **Shrinking smooth densities can reproduce arbitrary linear data on polynomial tests.**
Given any sequence of real linear functionals $L_n$ on $\mathbb R[X]$, there are smooth
real functions $f_n$ with closed support in $(0,1/(n+1))$. Each point eventually has a
neighborhood (possibly depending on $n$) on which $f_n$ is zero. For every fixed polynomial
$p$, the equality $\int_0^1 p(x) f_n(x)\,dx=L_n(p)$ holds for all sufficiently large $n$.

Source: proved here. -/
theorem exists_eventually_exact_polynomial_tests (L : ℕ → ℝ[X] →ₗ[ℝ] ℝ) :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (f n)) ∧
      (∀ n, tsupport (f n) ⊆ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ∧
      (∀ x : ℝ, ∀ᶠ n in atTop, f n =ᶠ[𝓝 x] 0) ∧
      ∀ p : ℝ[X], ∀ᶠ n in atTop, (∫ x in (0 : ℝ)..1, p.eval x * f n x) = L n p := by
  obtain ⟨f, hf, hs, hz, hm⟩ := exists_eventually_vanishing_prescribed_moments (fun n ↦ n+1)
    (fun n k ↦ L n (Polynomial.X ^ k))
  refine ⟨f, hf, hs, hz, fun p ↦ ?_⟩
  induction p using Polynomial.induction_on' with
  | monomial k c =>
    filter_upwards [eventually_ge_atTop k] with n hn
    simp_rw [Polynomial.eval_monomial, mul_assoc, intervalIntegral.integral_const_mul,
      hm n k (by omega), ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
      map_smul, smul_eq_mul]
  | add p q hp hq =>
    filter_upwards [hp, hq] with n h₁ h₂
    simp_rw [Polynomial.eval_add, add_mul]
    have hI (r : ℝ[X]) : IntervalIntegrable (fun x ↦ r.eval x * f n x) volume 0 1 :=
      (r.continuous.mul (hf n).continuous).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hI p) (hI q), h₁, h₂, map_add]

end MathlibExt.MomentRealization
