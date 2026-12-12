/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Picard iteration for the quadratic initial value problem

For $y'=y^2$ with $y(0)=1$, each iteration fixes one more coefficient of the geometric
series. The other coefficients stay between zero and one. This gives a geometric bound on
the error even for negative inputs, where successive terms need not increase.
-/

public section

open Polynomial Set Filter Topology

namespace Real

/-- **Picard iterates for the square of the unknown function.**
Start with the constant function $P_0=1$. For $n\ge0$ and $x\in\mathbb R$, set
$P_{n+1}(x)=1+\int_0^x P_n(t)^2\,dt$, with the oriented interval integral.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.7, p. 300,
https://www.jirka.org/ra/, asks for iteration of the integral equation for $y'=y^2$,
$y(0)=1$, from the constant initial iterate. -/
@[expose] noncomputable def quadraticPicard : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => 1 + ∫ t in 0..x, quadraticPicard n t ^ 2

/-- **The linear and cubic iterates of the quadratic Picard scheme.**
Starting from $P_0=1$ for $y'=y^2$, $y(0)=1$, the next two functions have values
$P_1(x)=1+x$ and $P_2(x)=1+x+x^2+x^3/3$ for all real $x$.

Source: Computing the first iterates is posed as an exercise in Jiří Lebl, *Basic Analysis I*,
v6.3, §7.6, Exercise 7.6.7, p. 300, https://www.jirka.org/ra/. The formulas are derived here. -/
theorem quadraticPicard_first_two (x : ℝ) : quadraticPicard 1 x = 1 + x ∧
    quadraticPicard 2 x = 1 + x + x ^ 2 + x ^ 3 / 3 := by
  have h₁ (t : ℝ) : quadraticPicard 1 t = 1 + t := by simp [quadraticPicard]
  refine ⟨h₁ x, ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 + u ^ 3 / 3) ((1 + t) ^ 2) t := by
    convert ((hasDerivAt_id t |>.add ((hasDerivAt_id t).pow 2)).add
      (((hasDerivAt_id t).pow 3).div_const 3)) using 1 <;> first | rfl | (norm_num; ring)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun t _ ↦ hd t)
    (by exact (by fun_prop : Continuous (fun t : ℝ ↦ (1 + t) ^ 2)).intervalIntegrable _ _)
  change 1 + (∫ t in 0..x, quadraticPicard 1 t ^ 2) = _
  simp_rw [h₁, hi]
  ring

private noncomputable def prim (p : ℝ[X]) : ℝ[X] :=
  p.sum fun k c ↦ monomial (k + 1) (c / (k + 1))

private lemma prim_deriv (p : ℝ[X]) : derivative (prim p) = p := by
  conv_rhs => rw [← p.sum_monomial_eq]
  rw [prim, Polynomial.sum, derivative_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_monomial]
  simp [div_mul_cancel₀ _ (show (k : ℝ) + 1 ≠ 0 by positivity)]

private lemma prim_zero (p : ℝ[X]) : (prim p).coeff 0 = 0 := by
  simp [prim, coeff_monomial, Polynomial.sum]

private noncomputable def poly : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => 1 + prim (poly n ^ 2)

private lemma poly_zero (n : ℕ) : (poly n).coeff 0 = 1 := by cases n <;> simp [poly, prim_zero]

private lemma poly_deriv (n : ℕ) : derivative (poly (n + 1)) = poly n ^ 2 := by
  simp [poly, prim_deriv]

private lemma poly_eval (n : ℕ) (x : ℝ) : (poly n).eval x = quadraticPicard n x := by
  induction n generalizing x with
  | zero => simp [poly, quadraticPicard]
  | succ n ih =>
    have hi : ∫ t in 0..x, ((poly n).eval t) ^ 2 =
        (poly (n + 1)).eval x - (poly (n + 1)).eval 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _; simpa [poly_deriv] using (poly (n + 1)).hasDerivAt t
      · exact ((poly n).differentiable.continuous.pow 2).intervalIntegrable _ _
    have h₀ : (poly (n + 1)).eval 0 = 1 := by rw [← coeff_zero_eq_eval_zero, poly_zero]
    simp_rw [ih] at hi
    rw [quadraticPicard]; linarith

private lemma coeff_rec (n k : ℕ) :
    (poly (n + 1)).coeff (k + 1) * (k + 1 : ℝ) =
      ∑ p ∈ Finset.antidiagonal k, (poly n).coeff p.1 * (poly n).coeff p.2 := by
  rw [← coeff_derivative, poly_deriv, pow_two, coeff_mul]

private lemma coeff_bounds (n k : ℕ) : (poly n).coeff k ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing k with
  | zero => by_cases h : k = 0 <;> simp [poly, Polynomial.coeff_one, h]
  | succ n ih =>
    cases k with
    | zero => simp [poly_zero]
    | succ k =>
      have hn := Finset.sum_nonneg (s := Finset.antidiagonal k)
        (fun (p : ℕ × ℕ) _ ↦ mul_nonneg (ih p.1).1 (ih p.2).1)
      have hu := Finset.sum_le_sum (s := Finset.antidiagonal k) (g := fun _ ↦ (1 : ℝ))
        (fun (p : ℕ × ℕ) _ ↦ (mul_le_of_le_one_left (ih p.2).1 (ih p.1).2).trans (ih p.2).2)
      rw [← coeff_rec] at hn hu
      exact ⟨nonneg_of_mul_nonneg_left hn (by positivity),
        le_of_mul_le_mul_right (a := (k : ℝ) + 1) (by simpa using hu) (by positivity)⟩

private lemma coeff_fixed (n k : ℕ) (hk : k ≤ n) : (poly n).coeff k = 1 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact poly_zero 0
  | succ n ih =>
    cases k with
    | zero => exact poly_zero _
    | succ k =>
      have H := coeff_rec n k
      have he (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal k) :
          (poly n).coeff p.1 * (poly n).coeff p.2 = 1 := by
        have hp' := Finset.mem_antidiagonal.mp hp
        rw [ih _ (by omega), ih _ (by omega), one_mul]
      rw [Finset.sum_congr rfl he] at H
      exact mul_right_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity) (by simpa using H)

private lemma eval_tsum (p : ℝ[X]) (x : ℝ) : p.eval x = ∑' k, p.coeff k * x ^ k := by
  rw [eval_eq_sum, Polynomial.sum, tsum_eq_sum (s := p.support)]
  intro k hk; simp [notMem_support_iff.mp hk]

/-- **A geometric tail bound for quadratic Picard iteration.**
For $|x|<1$, the error after $n$ iterations from the constant one satisfies
$|P_n(x)-1/(1-x)|\le |x|^{n+1}/(1-|x|)$.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.7, p. 300,
https://www.jirka.org/ra/, asks for local pointwise convergence. The bound and the range
$|x|<1$ are derived here. -/
theorem quadraticPicard_error_le (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    |quadraticPicard n x - 1 / (1 - x)| ≤ |x| ^ (n + 1) / (1 - |x|) := by
  let d (k : ℕ) := (poly n).coeff k * x ^ k - x ^ k
  have hd (k : ℕ) : ‖d k‖ ≤ |x| ^ k := by
    rw [show d k = ((poly n).coeff k - 1) * x ^ k by dsimp [d]; ring,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonpos (sub_nonpos.mpr (coeff_bounds n k).2)]
    exact mul_le_of_le_one_left (by positivity) (by linarith [(coeff_bounds n k).1])
  have hgeom := hasSum_geometric_of_lt_one (abs_nonneg x) hx
  have hsum : Summable d := hgeom.summable.of_norm_bounded hd
  have hgeo := hasSum_geometric_of_norm_lt_one (show ‖x‖ < 1 by simpa using hx)
  have hp : Summable (fun k ↦ (poly n).coeff k * x ^ k) := by
    apply summable_of_ne_finset_zero (s := (poly n).support)
    intro k hk; simp [notMem_support_iff.mp hk]
  have he : (∑' k, d k) = quadraticPicard n x - 1 / (1 - x) := by
    rw [show (∑' k, d k) = _ from hp.tsum_sub hgeo.summable, ← eval_tsum, poly_eval,
      hgeo.tsum_eq, one_div]
  have hcut := hsum.sum_add_tsum_nat_add (n + 1)
  have hz : ∑ k ∈ Finset.range (n + 1), d k = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [d, coeff_fixed n k (by simpa using hk)]
  rw [hz, zero_add] at hcut
  have htail := (summable_nat_add_iff (n + 1)).mpr hgeom.summable
  have hnorm := Summable.of_nonneg_of_le (fun k ↦ norm_nonneg (d (k + (n + 1))))
    (fun k ↦ hd (k + (n + 1))) htail
  rw [← he, ← hcut, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hnorm).trans ((hnorm.tsum_le_tsum (fun k ↦ hd _) htail).trans ?_)
  simp_rw [pow_add]
  rw [tsum_mul_right, hgeom.tsum_eq, div_eq_mul_inv, mul_comm]

/-- **Convergence of the quadratic Picard iterates on the open unit interval about zero.**
At every real $x$ with $|x|<1$, the Picard iterates for $y'=y^2$ starting from one converge
to $1/(1-x)$.

Source: Local convergence to this limit is posed as an exercise in Jiří Lebl, *Basic Analysis I*,
v6.3, §7.6, Exercise 7.6.7, p. 300, https://www.jirka.org/ra/. The explicit interval of
convergence stated here is derived here. -/
theorem tendsto_quadraticPicard {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n ↦ quadraticPicard n x) atTop (𝓝 (1 / (1 - x))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ quadraticPicard_error_le n hx)
  simpa [pow_succ] using (((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).mul_const
    |x|).div_const (1 - |x|))

end Real
