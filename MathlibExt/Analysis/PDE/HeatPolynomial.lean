/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Bivariate
public import MathlibExt.Analysis.PDE.HeatKernelInitialValueBenchmark
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.Analysis.PDE.HeatKernelExponentialGrowth
import MathlibExt.Analysis.PDE.HeatKernelUniqueness

/-!
# Polynomial solutions of the heat equation on the line

For a real polynomial $q$, the function $u(x, t) = \sum_{k \ge 0} t^k q^{(2k)}(x) / k!$ is the only
polynomial in $(x, t)$ that solves the heat equation $u_t = u_{xx}$ on $\mathbb{R}^2$ with
$u(x, 0) = q(x)$. For $t > 0$ it is the convolution of $q$ with the Gaussian heat kernel, an
absolutely convergent integral.

## Main result

* `heatPolynomial_unique_eq_heatSolution`: the sum has finitely many nonzero terms; a polynomial
  in $(x, t)$ solves the heat equation with initial values $q$ exactly when it is $u$; and for
  $t > 0$ the Gaussian integral of $q$ converges and equals $u(x, t)$.

## Implementation notes

Polynomials in $(x, t)$ are Mathlib's bivariate polynomials `ℝ[X][Y]`, evaluated by
`Polynomial.evalEval`, with $t$ the outer variable. That $u$ solves the equation is the direct
computation of the source. Uniqueness and the integral formula both come from the uniqueness
theorem for classical heat solutions of exponential growth,
`MathlibExt.Analysis.PDE.HeatKernel.eq_heatSolution_of_exp_growth`: a polynomial solution grows at
most like $e^{|x|}$ uniformly on each strip $0 \le t \le T$, so for $t \ge 0$ it is the heat-kernel
solution of its initial values, and two polynomials in $t$ that agree for all $t \ge 0$ agree for
all $t$. The source instead matches the coefficients of the powers of $t$.

## References

* [D.-H. Tsai, *PDE Teaching for Spring, 2023* (§3.1, pp. 4–5)][tsai2023pde]
-/

@[expose] public section

open Polynomial MeasureTheory Set
open scoped Polynomial.Bivariate Nat

namespace MathlibExt.Analysis.PDE.HeatPolynomial

open MathlibExt.Analysis.HeatKernelWanted.Analysis.ODE (heatSolution heatSolution_eq_kernel)

/-! ### Polynomial functions of one and two variables -/

/-- The `n`-th derivative of a real polynomial function is the polynomial function of the `n`-th
formal derivative. -/
private theorem iteratedDeriv_eval (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

/-- A real polynomial function is bounded by a constant multiple of `exp |x|`. -/
private theorem exists_abs_eval_le_mul_exp (p : ℝ[X]) :
    ∃ M, 0 ≤ M ∧ ∀ x, |p.eval x| ≤ M * Real.exp |x| := by
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (i ! : ℝ), by positivity,
    fun x => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hf : (0 : ℝ) < i ! := by exact_mod_cast i.factorial_pos
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) i
  rw [div_le_iff₀ hf] at h
  linarith

/-- A bivariate polynomial evaluated as a finite sum over the powers of its outer variable. -/
private theorem evalEval_eq_sum (P : ℝ[X][Y]) (x t : ℝ) :
    P.evalEval x t = ∑ k ∈ Finset.range (P.natDegree + 1), (P.coeff k).eval x * t ^ k := by
  rw [evalEval, eval_eq_sum_range (p := P) (C t), eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_C]

/-- A bivariate polynomial is jointly continuous, here with the outer variable first. -/
private theorem continuous_evalEval (P : ℝ[X][Y]) :
    Continuous fun p : ℝ × ℝ => P.evalEval p.2 p.1 := by
  simp_rw [evalEval_eq_sum]
  exact continuous_finsetSum _ fun k _ =>
    ((P.coeff k).continuous.comp continuous_snd).mul (continuous_fst.pow k)

/-- The derivative of a bivariate polynomial in its outer variable. -/
private theorem hasDerivAt_evalEval_outer (P : ℝ[X][Y]) (x t : ℝ) :
    HasDerivAt (fun s => P.evalEval x s) ((P.map (evalRingHom x)).derivative.eval t) t := by
  simp_rw [← map_evalRingHom_eval]
  exact (P.map (evalRingHom x)).hasDerivAt t

/-- A bivariate polynomial is smooth in its inner variable. -/
private theorem contDiff_evalEval_inner (P : ℝ[X][Y]) (t : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n fun y => P.evalEval y t := by
  have h : (fun y : ℝ => P.evalEval y t) = fun y => aeval y (P.eval (C t)) := by
    funext y
    exact (congrFun (coe_aeval_eq_eval y) (P.eval (C t))).symm
  rw [h]
  exact (P.eval (C t)).contDiff_aeval n

/-- A bivariate polynomial `P(x, t)` grows at most like `exp |x|`, uniformly for `t ∈ [0, T]`. -/
private theorem hasExpGrowthOnStrip_evalEval (P : ℝ[X][Y]) (T : ℝ) :
    HeatWholeLine.HasExpGrowthOnStrip (fun t x => P.evalEval x t) T := by
  choose M hM0 hM using fun k => exists_abs_eval_le_mul_exp (P.coeff k)
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), M k * |T| ^ k, 1,
    Finset.sum_nonneg fun k _ => mul_nonneg (hM0 k) (pow_nonneg (abs_nonneg T) k), zero_le_one,
    fun t ht x => ?_⟩
  change |P.evalEval x t| ≤ _
  rw [evalEval_eq_sum, one_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have htT : |t| ≤ |T| := by
    rw [abs_of_nonneg ht.1, abs_of_nonneg (ht.1.trans ht.2)]
    exact ht.2
  rw [abs_mul, abs_pow]
  calc |(P.coeff k).eval x| * |t| ^ k ≤ (M k * Real.exp |x|) * |T| ^ k :=
        mul_le_mul (hM k x) (pow_le_pow_left₀ (abs_nonneg t) htT k) (by positivity)
          (mul_nonneg (hM0 k) (Real.exp_pos _).le)
    _ = M k * |T| ^ k * Real.exp |x| := by ring

/-- A polynomial solution of the heat equation agrees, at nonnegative times, with the heat-kernel
solution of its initial values. -/
private theorem eq_heatSolution_of_evalEval {v : ℝ → ℝ → ℝ} {q : ℝ[X]} {P : ℝ[X][Y]}
    (hP : ∀ x t, v x t = P.evalEval x t)
    (hpde : ∀ x t, deriv (v x) t = iteratedDeriv 2 (fun y => v y t) x)
    (h0 : ∀ x, v x 0 = q.eval x) {x t : ℝ} (ht : 0 ≤ t) :
    v x t = HeatKernel.heatSolution (fun y => q.eval y) t x := by
  have hv : v = fun x t => P.evalEval x t := funext fun x => funext fun t => hP x t
  subst hv
  obtain ⟨M, hM0, hM⟩ := exists_abs_eval_le_mul_exp q
  have h := HeatKernel.eq_heatSolution_of_exp_growth (u := fun t x => P.evalEval x t)
    (ut := fun t x => deriv (fun s => P.evalEval x s) t) (f := fun y => q.eval y) (ν := 1)
    (T := t) one_pos q.continuous
    ⟨M, 1, hM0, zero_le_one, fun y => by simpa only [one_mul] using hM y⟩
    (continuous_evalEval P).continuousOn
    (fun s _ y => (contDiff_evalEval_inner P s 2).contDiffAt)
    (fun s _ y => (hasDerivAt_evalEval_outer P y s).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun s _ y => by rw [one_mul]; exact hpde y s)
    (hasExpGrowthOnStrip_evalEval P t) h0 t ⟨ht, le_rfl⟩ x
  simpa only [one_mul] using h

/-! ### The heat polynomial of a polynomial -/

/-- The heat polynomial of `q`, as a bivariate polynomial in `(x, t)`. -/
private noncomputable def heatPoly (q : ℝ[X]) : ℝ[X][Y] :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (C ((k ! : ℝ)⁻¹) * derivative^[2 * k] q) * Y ^ k

/-- Even derivatives of order beyond the degree vanish. -/
private theorem iterate_derivative_two_mul_eq_zero (q : ℝ[X]) {k : ℕ} (hk : q.natDegree < k) :
    derivative^[2 * k] q = 0 :=
  iterate_derivative_eq_zero (by omega)

/-- The series of the heat polynomial is a finite sum. -/
private theorem tsum_heat_eq_sum (q : ℝ[X]) (x t : ℝ) :
    ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x =
      ∑ k ∈ Finset.range (q.natDegree + 1), t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x :=
  tsum_eq_sum fun k hk => by
    rw [iterate_derivative_two_mul_eq_zero q (by simpa using hk), eval_zero, mul_zero]

/-- The series of the heat polynomial is the evaluation of `heatPoly q`. -/
private theorem tsum_heat_eq_evalEval (q : ℝ[X]) (x t : ℝ) :
    ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x = (heatPoly q).evalEval x t := by
  rw [tsum_heat_eq_sum, heatPoly, evalEval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [evalEval_mul, evalEval_C, evalEval_pow, evalEval_X, eval_mul, eval_C]
  ring

/-- The time derivative of the heat polynomial. -/
private theorem hasDerivAt_tsum_heat_time (q : ℝ[X]) (x t : ℝ) :
    HasDerivAt (fun s => ∑' k : ℕ, s ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x)
      (∑ k ∈ Finset.range (q.natDegree + 1),
        t ^ k / (k ! : ℝ) * (derivative^[2 * (k + 1)] q).eval x) t := by
  simp_rw [tsum_heat_eq_sum]
  have h := HasDerivAt.fun_sum (u := Finset.range (q.natDegree + 1))
    (A := fun k s => s ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x)
    (A' := fun k => (k : ℝ) * t ^ (k - 1) / (k ! : ℝ) * (derivative^[2 * k] q).eval x)
    (x := t) (fun k _ => ((hasDerivAt_pow k t).div_const _).mul_const _)
  convert h using 1
  conv_lhs => rw [Finset.sum_range_succ]
  conv_rhs => rw [Finset.sum_range_succ']
  rw [iterate_derivative_two_mul_eq_zero q (Nat.lt_succ_self _)]
  simp only [eval_zero, mul_zero, add_zero, Nat.cast_zero, zero_mul, zero_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The second space derivative of the heat polynomial. -/
private theorem iteratedDeriv_tsum_heat_space (q : ℝ[X]) (x t : ℝ) :
    iteratedDeriv 2 (fun y => ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval y) x =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        t ^ k / (k ! : ℝ) * (derivative^[2 * (k + 1)] q).eval x := by
  have h : (fun y => ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval y) =
      fun y => (∑ k ∈ Finset.range (q.natDegree + 1),
        C (t ^ k / (k ! : ℝ)) * derivative^[2 * k] q).eval y := by
    funext y
    rw [tsum_heat_eq_sum, eval_finsetSum]
    simp only [eval_mul, eval_C]
  rw [h, iteratedDeriv_eval]
  dsimp only
  rw [iterate_derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C, ← Function.iterate_add_apply,
    show 2 + 2 * k = 2 * (k + 1) by ring]

/-- The heat polynomial at time zero is the initial polynomial. -/
private theorem tsum_heat_zero (q : ℝ[X]) (x : ℝ) :
    ∑' k : ℕ, (0 : ℝ) ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x = q.eval x := by
  rw [tsum_heat_eq_sum, Finset.sum_range_succ']
  simp

/-- **Polynomial solutions of the heat equation and their Gaussian integral.**

Let $q$ be a real polynomial in one variable, write $q^{(m)}$ for its $m$-th derivative, with
$q^{(0)} = q$, and let

$$u(x, t) = \sum_{k \ge 0} \frac{t^k}{k!}\, q^{(2k)}(x), \qquad x, t \in \mathbb{R}.$$

Only finitely many of the polynomials $q^{(2k)}$ are nonzero, so the sum has finitely many nonzero
terms. A function $v \colon \mathbb{R}^2 \to \mathbb{R}$ is a polynomial in $(x, t)$, that is
$v(x, t) = P(x, t)$ for a real polynomial $P$ in two variables, with
$\partial_t v(x, t) = \partial_x^2 v(x, t)$ at every point $(x, t) \in \mathbb{R}^2$ and
$v(x, 0) = q(x)$ for every $x \in \mathbb{R}$, if and only if $v = u$. For every $x \in \mathbb{R}$
and every $t > 0$, the function $y \mapsto e^{-(x - y)^2/(4t)}\, q(y)$ is Lebesgue integrable on
$\mathbb{R}$, and $u(x, t)$ equals the heat-kernel solution of $q$ at time $t$ and position $x$:

$$u(x, t) = \frac{1}{\sqrt{4 \pi t}} \int_{\mathbb{R}} e^{-(x - y)^2/(4t)}\, q(y)\, dy.$$

Source: [D.-H. Tsai, *PDE Teaching for Spring, 2023* (§3.1, (16)–(17), pp. 4–5, and Remark 3.8,
(22), p. 5)][tsai2023pde], which states this for a polynomial initial datum of degree
$n \in \mathbb{N} \cup \{0\}$. -/
theorem heatPolynomial_unique_eq_heatSolution (q : ℝ[X]) :
    {k : ℕ | derivative^[2 * k] q ≠ 0}.Finite ∧
    (∀ v : ℝ → ℝ → ℝ,
      ((∃ P : ℝ[X][Y], ∀ x t, v x t = P.evalEval x t) ∧
        (∀ x t, deriv (v x) t = iteratedDeriv 2 (fun y => v y t) x) ∧
        ∀ x, v x 0 = q.eval x) ↔
      v = fun x t => ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x) ∧
    ∀ x t, 0 < t →
      Integrable (fun y => Real.exp (-((x - y) ^ 2) / (4 * t)) * q.eval y) ∧
        ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x =
          heatSolution (fun y => q.eval y) t x := by
  set u : ℝ → ℝ → ℝ := fun x t => ∑' k : ℕ, t ^ k / (k ! : ℝ) * (derivative^[2 * k] q).eval x
  have hpoly : ∀ x t, u x t = (heatPoly q).evalEval x t := tsum_heat_eq_evalEval q
  have hpde : ∀ x t, deriv (u x) t = iteratedDeriv 2 (fun y => u y t) x := fun x t =>
    (hasDerivAt_tsum_heat_time q x t).deriv.trans (iteratedDeriv_tsum_heat_space q x t).symm
  have h0 : ∀ x, u x 0 = q.eval x := tsum_heat_zero q
  refine ⟨?_, fun v => ⟨fun ⟨⟨P, hP⟩, hv, hv0⟩ => ?_, fun h => ?_⟩, fun x t ht => ⟨?_, ?_⟩⟩
  · refine (Finset.range (q.natDegree + 1)).finite_toSet.subset fun k hk => ?_
    by_contra hk'
    exact hk (iterate_derivative_two_mul_eq_zero q (by simpa using hk'))
  · funext x t
    have hD : ∀ s, 0 ≤ s → (P - heatPoly q).evalEval x s = 0 := fun s hs => by
      rw [evalEval_sub, ← hP, ← hpoly, eq_heatSolution_of_evalEval hP hv hv0 hs,
        eq_heatSolution_of_evalEval hpoly hpde h0 hs, sub_self]
    have hz : (P - heatPoly q).map (evalRingHom x) = 0 :=
      eq_zero_of_infinite_isRoot _ ((Set.Ici_infinite 0).mono fun s hs => by
        change eval s ((P - heatPoly q).map (evalRingHom x)) = 0
        rw [map_evalRingHom_eval]
        exact hD s hs)
    have h := congrArg (eval t) hz
    rw [map_evalRingHom_eval, eval_zero, evalEval_sub, sub_eq_zero, ← hP, ← hpoly] at h
    exact h
  · rw [h]
    exact ⟨⟨heatPoly q, hpoly⟩, hpde, h0⟩
  · obtain ⟨M, hM0, hM⟩ := exists_abs_eval_le_mul_exp q
    have hg : HasExpGrowth (fun y => q.eval y) :=
      ⟨M, 1, hM0, zero_le_one, fun y => by simpa only [one_mul] using hM y⟩
    have hi := (HeatKernel.integrable_heatKernel_mul_of_exp_growth
      q.continuous.aestronglyMeasurable hg ht x).const_mul ((4 * Real.pi * t) ^ ((1 : ℝ) / 2))
    refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
    have hc : (4 * Real.pi * t) ^ ((1 : ℝ) / 2) * (4 * Real.pi * t) ^ (-1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add (by positivity)]
      norm_num
    simp only [HeatKernel.heatKernel_real]
    calc (4 * Real.pi * t) ^ ((1 : ℝ) / 2) *
          ((4 * Real.pi * t) ^ (-1 / 2 : ℝ) * Real.exp (-(x - y) ^ 2 / (4 * t)) * q.eval y)
        = ((4 * Real.pi * t) ^ ((1 : ℝ) / 2) * (4 * Real.pi * t) ^ (-1 / 2 : ℝ)) *
          (Real.exp (-(x - y) ^ 2 / (4 * t)) * q.eval y) := by ring
      _ = Real.exp (-((x - y) ^ 2) / (4 * t)) * q.eval y := by rw [hc, one_mul]
  · rw [heatSolution_eq_kernel]
    exact eq_heatSolution_of_evalEval hpoly hpde h0 ht.le

end MathlibExt.Analysis.PDE.HeatPolynomial
