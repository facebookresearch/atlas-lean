/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The corrected trapezoidal rule for an $L^2$ derivative

The endpoint coefficients, integral remainder and extremizing function come from derivatives
of the same polynomial. A second integration by parts computes the exact norm of the kernel.
-/

public noncomputable section
namespace CorrectedTrapezoid
open Real MeasureTheory Set Finset Filter Polynomial

/-- **Endpoint-derivative quadrature.** The rule of order $n\ge1$ applied to derivative data
$F_k=f^{(k)}$, with $h=b-a$, weights $F_k(a)+(-1)^kF_k(b)$ by
$h^{k+1}\binom n{k+1}(2n-k-1)!/(2n)!$ for $0\le k<n$. At order zero it is an empty sum.

Source: E. Talvila, *Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces*,
[arXiv:1604.08643v1](https://arxiv.org/pdf/1604.08643v1), Corollary 2.4, (2.5), p. 5. -/
@[expose] def endpointRule (n : ℕ) (a b : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∑ k ∈ range n,
    ((n.choose (k + 1) : ℝ) * (2 * n - 1 - k).factorial / (2 * n).factorial * (b - a) ^ (k + 1)) *
    (F k a + (-1) ^ k * F k b)

/-- **Rodrigues polynomial for the corrected trapezoidal rule.** Set $A=(X-a)^n(X-b)^n/(2n)!$.
For $a<b$, its $n$th derivative is the remainder kernel $\phi_n/n!$, where $\phi_n$ is Talvila's
monic shifted Legendre polynomial.

Source: E. Talvila, *Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces*,
[arXiv:1604.08643v1](https://arxiv.org/pdf/1604.08643v1), Corollary 2.4 and its proof,
pp. 5–6, identify the scaled Legendre kernel. Its explicit polynomial primitive is used here. -/
@[expose] def endpointExtremizer (n : ℕ) (a b : ℝ) : ℝ[X] :=
  C ((2 * n).factorial : ℝ)⁻¹ * ((X - C a) ^ n * (X - C b) ^ n)
private abbrev D (k : ℕ) (p : ℝ[X]) := derivative^[k] p
private abbrev kernel (n : ℕ) (a b : ℝ) := D n (endpointExtremizer n a b)
private abbrev wt (n k : ℕ) (a b : ℝ) : ℝ :=
  (n.choose (k + 1) : ℝ) * (2 * n - 1 - k).factorial / (2 * n).factorial * (b - a) ^ (k + 1)
private abbrev cap (n : ℕ) (a b : ℝ) : ℝ :=
  n.factorial * (b - a) ^ n * sqrt (b - a) /
      ((2 * n).factorial * sqrt (2 * (n : ℝ) + 1))
private lemma D_D (p : ℝ[X]) (j k : ℕ) : D j (D k p) = D (j + k) p :=
  (Function.iterate_add_apply ..).symm
private lemma D_at (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    (D k p).eval x = k.factorial * (taylor x p).coeff k := by
  rw [D, ← factorial_smul_hasseDeriv, taylor_coeff]; simp [nsmul_eq_mul]
private lemma at_right (n k : ℕ) (a b : ℝ) :
    (D k (endpointExtremizer n a b)).eval b = k.factorial * ((2 * n).factorial : ℝ)⁻¹ *
      (if n ≤ k then (b - a) ^ (n - (k - n)) * (n.choose (k - n) : ℝ) else 0) := by
  rw [D_at, endpointExtremizer, taylor_mul, taylor_C, taylor_mul, taylor_pow, taylor_pow,
    taylor_X_sub_C,
    map_sub, taylor_X, taylor_C, show X + C b - C a = X + C (b - a) by rw [map_sub]; ring,
    coeff_C_mul, coeff_mul_X_pow', coeff_X_add_C_pow]; ring
private lemma at_left (n k : ℕ) (a b : ℝ) :
    (D k (endpointExtremizer n a b)).eval a = k.factorial * ((2 * n).factorial : ℝ)⁻¹ *
      (if n ≤ k then (a - b) ^ (n - (k - n)) * (n.choose (k - n) : ℝ) else 0) := by
  have symm : endpointExtremizer n a b = endpointExtremizer n b a := by
    simp [endpointExtremizer, mul_comm]
  rw [symm, at_right]
private lemma kernel_top (n : ℕ) (a b : ℝ) : D n (kernel n a b) = 1 := by
  rw [D_D]; let p := D (n + n) (endpointExtremizer n a b)
  have hd : (endpointExtremizer n a b).natDegree ≤ n + n := by
    apply (natDegree_C_mul_le ..).trans; rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
      (pow_ne_zero _ (X_sub_C_ne_zero _)), natDegree_pow, natDegree_pow]; simp
  have z : p.natDegree = 0 := by
    have t := natDegree_iterate_derivative (endpointExtremizer n a b) (n + n)
    dsimp [p, D]; omega
  have e : p.eval b = 1 := by
    dsimp only [p]; rw [at_right]; simp [two_mul, show n ≤ n + n by omega, Nat.factorial_ne_zero]
  change p = 1; rw [eq_C_of_natDegree_eq_zero z]
  rw [eq_C_of_natDegree_eq_zero z, eval_C] at e; simp [e]
private lemma endpoints {n k : ℕ} (hk : k < n) (a b : ℝ) :
    (D (n - 1 - k) (kernel n a b)).eval b = wt n k a b ∧
    (D (n - 1 - k) (kernel n a b)).eval a = (-1) ^ (k + 1) * wt n k a b := by
  rw [D_D, show n - 1 - k + n = 2 * n - 1 - k by omega, at_right, at_left]
  have h : n ≤ 2 * n - 1 - k := by omega
  simp only [ite_eq_left h, show 2 * n - 1 - k - n = n - (k + 1) by omega,
    Nat.sub_sub_self (by omega : k + 1 ≤ n), Nat.choose_symm hk]
  dsimp [wt]; constructor
  · ring
  · rw [show a - b = (-1) * (b - a) by ring, mul_pow]; ring
private lemma poly_ac (p : ℝ[X]) (a b : ℝ) : AbsolutelyContinuousOnInterval p.eval a b := by
  apply ContDiffOn.absolutelyContinuousOnInterval
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
    (p.contDiff_aeval (𝕜 := ℝ) 1).contDiffOn (s := uIcc a b)

private lemma iterated_parts (n : ℕ) {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ → ℝ)
    (ac : ∀ k < n, AbsolutelyContinuousOnInterval (F k) a b)
    (der : ∀ k < n, deriv (F k) =ᵐ[volume.restrict (Ioc a b)] F (k + 1)) (p : ℝ[X]) :
    (∫ x in a..b, F 0 x * (D n p).eval x) = ∑ k ∈ range n,
      (-1 : ℝ) ^ k * (F k b * (D (n - 1 - k) p).eval b - F k a * (D (n - 1 - k) p).eval a) +
      (-1 : ℝ) ^ n * ∫ x in a..b, F n x * p.eval x := by
  let E (k : ℕ) := ∫ x in a..b, F k x * (D (n - k) p).eval x
  let B (k : ℕ) := F k b * (D (n - 1 - k) p).eval b - F k a * (D (n - 1 - k) p).eval a
  have step (k) (hk : k < n) : E k = B k - E (k + 1) := by
    let q := D (n - 1 - k) p
    have eq := (ac k hk).integral_mul_deriv_eq_deriv_mul (poly_ac q a b)
    have dq : q.derivative = D (n - k) p := by
      change derivative (derivative^[n - 1 - k] p) = derivative^[n - k] p
      rw [show n - k = (n - 1 - k) + 1 by omega, Function.iterate_succ_apply']
    simp_rw [Polynomial.deriv, dq] at eq
    have e : (∫ x in a..b, deriv (F k) x * q.eval x) = E (k + 1) := by
      apply intervalIntegral.integral_congr_ae_restrict; rw [uIoc_of_le hab]
      filter_upwards [der k hk] with x hx; simp only [hx, q, show n - (k + 1) = n - 1 - k by omega]
    rw [e] at eq; exact eq
  have aux (j) (hj : j ≤ n) : E 0 = (∑ k ∈ range j, (-1 : ℝ) ^ k * B k) + (-1 : ℝ) ^ j * E j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ, pow_succ, ih (by omega), step j (by omega)]; ring
  simpa only [E, B, Nat.sub_zero, Nat.sub_self, Function.iterate_zero_apply, D] using aux n le_rfl

private lemma error_repr {n : ℕ} {a b : ℝ} (hab : a ≤ b) (F : ℕ → ℝ → ℝ)
    (ac : ∀ k < n, AbsolutelyContinuousOnInterval (F k) a b)
    (der : ∀ k < n, deriv (F k) =ᵐ[volume.restrict (Ioc a b)] F (k + 1)) :
    (∫ x in a..b, F 0 x) - endpointRule n a b F =
      (-1 : ℝ) ^ n * ∫ x in a..b, F n x * (kernel n a b).eval x := by
  have e := iterated_parts n hab F ac der (kernel n a b)
  simp only [kernel_top, eval_one, mul_one] at e
  apply sub_eq_iff_eq_add.mpr; rw [e, add_comm _ (endpointRule ..)]; congr 1
  unfold endpointRule; apply sum_congr rfl; intro k hk; have z := endpoints (mem_range.mp hk) a b
  rw [z.1, z.2, pow_succ]; have s : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  linear_combination (wt n k a b * F k a) * s

private abbrev mom (a b : ℝ) (i j : ℕ) := ∫ x in a..b, (x - a) ^ i * (b - x) ^ j
private lemma beta_moment (a b : ℝ) (i j : ℕ) :
    mom a b i j =
      (i.factorial : ℝ) * j.factorial / (i + j + 1).factorial * (b - a) ^ (i + j + 1) := by
  induction j generalizing i with
  | zero =>
    have h (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t - a) ^ (i + 1))
        (((i : ℝ) + 1) * (x - a) ^ i) x := by
      convert ((hasDerivAt_id' x).sub_const a).pow (i + 1) using 1; simp
    have hc : Continuous (fun x : ℝ ↦ ((i : ℝ) + 1) * (x - a) ^ i) := by fun_prop
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ ↦ h x)
      (hc.intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul] at z; simp [mom, Nat.factorial_succ] at z ⊢
    field_simp [Nat.factorial_ne_zero]; linear_combination z
  | succ j ih =>
    let A (x : ℝ) := (x - a) ^ i * (b - x) ^ (j + 1)
    let B (x : ℝ) := (x - a) ^ (i + 1) * (b - x) ^ j
    have d (x : ℝ) : HasDerivAt (fun t : ℝ ↦ (t - a) ^ (i + 1) * (b - t) ^ (j + 1))
        (((i : ℝ) + 1) * A x - ((j : ℝ) + 1) * B x) x := by
      convert (((hasDerivAt_id' x).sub_const a).pow (i + 1)).mul
        (((hasDerivAt_id' x).const_sub b).pow (j + 1)) using 1; simp [A, B]; ring
    have ca : Continuous A := by dsimp [A]; fun_prop
    have cb : Continuous B := by dsimp [B]; fun_prop
    have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ ↦ d x)
      (((continuous_const.mul ca).sub (continuous_const.mul cb)).intervalIntegrable ..)
    have ia : IntervalIntegrable (fun x ↦ ((i : ℝ) + 1) * A x) volume a b :=
      (continuous_const.mul ca).intervalIntegrable ..
    have ib : IntervalIntegrable (fun x ↦ ((j : ℝ) + 1) * B x) volume a b :=
      (continuous_const.mul cb).intervalIntegrable ..
    rw [intervalIntegral.integral_sub ia ib, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at z
    change ((i : ℝ) + 1) * mom a b i (j + 1) - ((j : ℝ) + 1) * mom a b (i + 1) j = _ at z
    simp only [sub_self] at z
    have idx : (i + 1) + j + 1 = i + (j + 1) + 1 := by omega
    rw [ih (i + 1), idx, Nat.factorial_succ] at z
    rw [Nat.factorial_succ j]; push_cast at z ⊢
    have nf : ((i + (j + 1) + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    apply mul_left_cancel₀ (by positivity : (i : ℝ) + 1 ≠ 0)
    linear_combination z

private lemma kernel_sq (n : ℕ) (a b : ℝ) (hab : a < b) :
    (∫ x in a..b, ((kernel n a b).eval x) ^ 2) = (cap n a b) ^ 2 := by
  let p := endpointExtremizer n a b; let q := kernel n a b
  let F (k : ℕ) := (D k q).eval
  have der (k) : deriv (F k) = F (k + 1) := by
    funext x; dsimp [F]; rw [Polynomial.deriv]; simp only [D, Function.iterate_succ_apply']
  have e := iterated_parts n hab.le F (fun k _ ↦ poly_ac ..)
    (fun k _ ↦ (der k) ▸ EventuallyEq.rfl) p
  have vanish (k : ℕ) (hk : k ∈ range n) :
      (-1 : ℝ) ^ k * (F k b * (D (n - 1 - k) p).eval b - F k a * (D (n - 1 - k) p).eval a) = 0 := by
    have lt : n - 1 - k < n := by have := mem_range.mp hk; omega
    simp only [p, at_left, at_right, ite_eq_right (not_le.mpr lt), mul_zero, sub_self]
  rw [sum_eq_zero vanish, zero_add] at e
  have v (x : ℝ) : F n x * p.eval x =
      ((-1 : ℝ) ^ n / (2 * n).factorial) * ((x - a) ^ n * (b - x) ^ n) := by
    simp only [F, q, kernel_top, eval_one, one_mul, p, endpointExtremizer, eval_mul, eval_C,
      eval_pow, eval_sub, eval_X]
    rw [show x - b = (-1) * (b - x) by ring, mul_pow]; ring
  change (∫ x in a..b, q.eval x * q.eval x) = _ at e
  simp_rw [v] at e; rw [intervalIntegral.integral_const_mul] at e
  change _ = (-1 : ℝ) ^ n * ((-1) ^ n / (2 * n).factorial * mom a b n n) at e
  have clean : (∫ x in a..b, q.eval x * q.eval x) = mom a b n n / (2 * n).factorial := by
    rw [e]; calc
      _ = ((-1 : ℝ) ^ n * (-1) ^ n) * (mom a b n n / (2 * n).factorial) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  rw [beta_moment, ← two_mul, Nat.factorial_succ] at clean
  have h : 0 < b - a := sub_pos.mpr hab
  have s := Real.sq_sqrt h.le; have t := Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ) + 1)
  rw [show (∫ x in a..b, q.eval x ^ 2) = ∫ x in a..b, q.eval x * q.eval x by simp [sq], clean]
  dsimp [cap]; rw [div_pow, mul_pow, mul_pow, mul_pow, s, t]
  rw [show 2 * n + 1 = n + n + 1 by omega, pow_succ, pow_add]; push_cast
  field_simp [Nat.factorial_ne_zero]; ring

private lemma poly_L2 (p : ℝ[X]) (a b : ℝ) : MemLp p.eval 2 (volume.restrict (Ioc a b)) := by
  apply (memLp_two_iff_integrable_sq p.differentiable.continuous.aestronglyMeasurable).mpr
  exact ((p.differentiable.continuous.pow 2).continuousOn.integrableOn_compact
    (μ := volume) (K := Icc a b) isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma sharp_cs {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {K : ℝ} (hK : 0 < K) (normg : ∫ x, (g x) ^ 2 ∂μ = K ^ 2) :
    let A := ∫ x, (f x) ^ 2 ∂μ; let B := ∫ x, f x * g x ∂μ
    |B| ≤ K * sqrt A ∧ (|B| = K * sqrt A ↔ ∃ s : ℝ, f =ᵐ[μ] fun x ↦ s * g x) := by
  intro A B
  have intfg : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have sa : (sqrt A) ^ 2 = A := Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)
  have exp (s : ℝ) : (∫ x, (f x - s * g x) ^ 2 ∂μ) = A - 2 * s * B + s ^ 2 * K ^ 2 := by
    have alg (x) : (f x - s * g x) ^ 2 =
        (f x) ^ 2 - (2 * s) * (f x * g x) + s ^ 2 * (g x) ^ 2 := by ring
    have subint : Integrable (fun x ↦ (f x) ^ 2 - (2 * s) * (f x * g x)) μ :=
      hf.integrable_sq.sub (intfg.const_mul _)
    simp_rw [alg]; rw [integral_add subint (hg.integrable_sq.const_mul _),
      integral_sub hf.integrable_sq (intfg.const_mul _), integral_const_mul,
      integral_const_mul, normg]
  let s := B / K ^ 2
  have normres : (∫ x, (f x - s * g x) ^ 2 ∂μ) * K ^ 2 = A * K ^ 2 - B ^ 2 := by
    rw [exp]; dsimp [s]; field_simp; ring
  have nn : 0≤∫ x, (f x - s * g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have bound : |B| ≤ K * sqrt A := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hK.le (sqrt_nonneg _))).mp
    rw [sq_abs, mul_pow, sa]; nlinarith only [normres, mul_nonneg nn (sq_nonneg K)]
  refine ⟨bound, ?_, ?_⟩
  · intro eq; refine ⟨s, ?_⟩
    have z := congrArg (fun y : ℝ ↦ y ^ 2) eq
    change |B| ^ 2 = (K * sqrt A) ^ 2 at z; rw [sq_abs, mul_pow, sa] at z
    have zero : (∫ x, (f x - s * g x) ^ 2 ∂μ) = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hK.ne'); nlinarith only [normres, z]
    have intres := (hf.sub (hg.const_mul s)).integrable_sq
    have ae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) intres).mp zero
    filter_upwards [ae] with x hx; change (f x - s * g x) ^ 2 = 0 at hx
    nlinarith only [hx, sq_nonneg (f x - s * g x)]
  · rintro ⟨t, ae⟩
    have b : B = t * K ^ 2 := by
      change (∫ x, f x * g x ∂μ) = _; rw [← normg, ← integral_const_mul]; apply integral_congr_ae
      filter_upwards [ae] with x hx; rw [hx]; ring
    have a : A = t ^ 2 * K ^ 2 := by
      change (∫ x, (f x) ^ 2 ∂μ) = _; rw [← normg, ← integral_const_mul]; apply integral_congr_ae
      filter_upwards [ae] with x hx; rw [hx, mul_pow]
    rw [a, b, abs_mul, abs_of_nonneg (sq_nonneg K), Real.sqrt_mul (sq_nonneg t),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq hK.le]; ring

/-- **Talvila's sharp corrected trapezoidal rule in $L^2$.** Let $a<b$ and $n\ge0$.
For $k<n$ let $F_k$ be absolutely continuous on $[a,b]$, with derivative $F_{k+1}$ almost
everywhere there, and let $F_n$ be square-integrable. Put $h=b-a$ and
$A=(X-a)^n(X-b)^n/(2n)!$. Subtract the endpoint sum
$\sum_{k=0}^{n-1} h^{k+1}\binom n{k+1}(2n-k-1)!\,[F_k(a)+(-1)^k F_k(b)]/(2n)!$
from $\int_a^b F_0$. The resulting error is
$(-1)^n\int_a^b F_n A^{(n)}$, bounded in magnitude by
$n! h^n\sqrt h\,\|F_n\|_2/((2n)!\sqrt{2n+1})$. Equality holds exactly when
$F_n$ is a scalar multiple of $A^{(n)}$ almost everywhere. Lebesgue integration ignores the
endpoints; the rule uses the endpoint values of the absolutely continuous representatives.

Source: E. Talvila, *Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces*,
[arXiv:1604.08643v1](https://arxiv.org/pdf/1604.08643v1), Theorem 2.1, (2.1)–(2.2), p. 3,
and Corollary 2.4, (2.5)–(2.6), pp. 5–6. The paper discusses Hölder equality on p. 3; the
almost-everywhere equivalence and the order-zero case are proved here. -/
theorem endpointRule_error (n : ℕ) (a b : ℝ) (hab : a < b) (F : ℕ → ℝ → ℝ)
    (ac : ∀ k < n, AbsolutelyContinuousOnInterval (F k) a b)
    (d : ∀ k < n, deriv (F k) =ᵐ[volume.restrict (Ioc a b)] F (k + 1))
    (hL : MemLp (F n) 2 (volume.restrict (Ioc a b))) :
    let q := derivative^[n] (endpointExtremizer n a b)
    let E := (∫ x in a..b, F 0 x) - endpointRule n a b F
    let K := (n.factorial : ℝ) * (b - a) ^ n * sqrt (b - a) /
      ((2 * n).factorial * sqrt (2 * (n : ℝ) + 1))
    let L := sqrt (∫ x in a..b, (F n x) ^ 2)
    E = (-1 : ℝ) ^ n * (∫ x in a..b, F n x * q.eval x) ∧ |E| ≤ K * L ∧
      (|E| = K * L ↔ ∃ s : ℝ, F n =ᵐ[volume.restrict (Ioc a b)] fun x ↦ s * q.eval x) := by
  dsimp only
  have er := error_repr hab.le F ac d
  refine ⟨er, ?_⟩; rw [er, abs_mul]; simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have kg := kernel_sq n a b hab
  rw [intervalIntegral.integral_of_le hab.le] at kg
  have kp : 0 < cap n a b := by dsimp [cap]; have := sub_pos.mpr hab; positivity
  simpa only [intervalIntegral.integral_of_le hab.le] using
    sharp_cs hL (poly_L2 (kernel n a b) a b) kp kg

/-- **Attainment of the sharp $L^2$ quadrature error.** For $n\ge0$ and $a<b$, put
$A=(X-a)^n(X-b)^n/(2n)!$ and use its derivatives as the endpoint data. The quadrature sum is
zero, $A^{(n)}$ has positive $L^2$ norm, and the absolute error equals
$n!(b-a)^{n+1/2}\,\|A^{(n)}\|_2/((2n)!\sqrt{2n+1})$.

Source: E. Talvila, *Higher order corrected trapezoidal rules in Lebesgue and Alexiewicz spaces*,
[arXiv:1604.08643v1](https://arxiv.org/pdf/1604.08643v1), Theorem 2.1, p. 3, and
Corollary 2.4, (2.5)–(2.6), pp. 5–6. The explicit polynomial witness is obtained here by
taking the $n$th derivative of the data to be the scaled shifted Legendre kernel. The
order-zero case is proved here. -/
theorem endpointRule_attained (n : ℕ) (a b : ℝ) (hab : a < b) :
    let A := endpointExtremizer n a b
    let F := fun k : ℕ ↦ (derivative^[k] A).eval
    let L := sqrt (∫ x in a..b, (F n x) ^ 2)
    endpointRule n a b F = 0 ∧ 0 < L ∧ |(∫ x in a..b, F 0 x) - endpointRule n a b F| =
      (n.factorial : ℝ) * (b - a) ^ n * sqrt (b - a) /
      ((2 * n).factorial * sqrt (2 * (n : ℝ) + 1)) * L := by
  intro A F L
  have d (k : ℕ) : deriv (F k) = F (k + 1) := by
    funext x; change deriv ((derivative^[k] A).eval) x = (derivative^[k + 1] A).eval x
    rw [Polynomial.deriv, Function.iterate_succ_apply']
  have e := endpointRule_error n a b hab F (fun _ _ ↦ poly_ac ..)
    (fun k _ ↦ (d k) ▸ EventuallyEq.rfl) (poly_L2 _ _ _)
  have h : 0 < cap n a b := by dsimp [cap]; have := sub_pos.mpr hab; positivity
  refine ⟨?_, ?_, e.2.2.mpr ⟨1, by simp [F, A]⟩⟩
  · apply sum_eq_zero; intro k hk; have lt := mem_range.mp hk
    simp [F, A, at_left, at_right, not_le.mpr lt]
  · change 0 < sqrt (∫ x in a..b, ((kernel n a b).eval x) ^ 2)
    rw [kernel_sq n a b hab, Real.sqrt_sq h.le]; exact h

end CorrectedTrapezoid
