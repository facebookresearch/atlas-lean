/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Generalizations of several explicit formulas for Euler polynomials

Proofs of Lemma 2.3 (`eulerPoly_half_appell`), Lemma 2.4
(`powerSeriesOp_mul_X_sub`), and Theorem 4.4 (`eulerPolyGen_eq_sum`) from
Nouara Mokhtari, Rachid Boumahdi, and Farid Bencherif, "Generalizations of
Several Explicit Formulas for Euler Polynomials", *INTEGERS* 25 (2025),
Article A65 (<https://math.colgate.edu/~integers/vol25.html>).
-/
module

public import MathlibExt.NumberTheory.EulerPolynomialBinomialAverage
public import MathlibExt.NumberTheory.EulerPolynomialStirling
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.EulerPolynomialFormulasEulerPolyGenRecurrence
public import MathlibExt.NumberTheory.EulerPolynomialFormulasEulerPolyHalfEqSum
public import MathlibExt.NumberTheory.EulerPolynomialGeneralizedStirling
public import MathlibExt.NumberTheory.EulerPolynomialFormulasDoubleSum
public import MathlibExt.NumberTheory.EulerPolynomialFormulasAppell
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.EulerPolynomialFormulasWanted

/-! ### Shared exponential power series helpers -/

private theorem rescale_zero_exp {K : Type*} [Field K] [CharZero K] :
    PowerSeries.rescale (0 : K) (PowerSeries.exp K) = 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp
  | succ n => simp

private theorem rescale_exp_mul_rescale_exp {K : Type*} [Field K] [CharZero K] (a b : K) :
    PowerSeries.rescale a (PowerSeries.exp K) * PowerSeries.rescale b (PowerSeries.exp K) =
      PowerSeries.rescale (a + b) (PowerSeries.exp K) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, add_pow]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  have hfact : (k.factorial : K) * ((n - k).factorial : K) * (n.choose k : K) =
      (n.factorial : K) := by
    have hnat : k.factorial * (n - k).factorial * n.choose k = n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hle
      linarith
    exact_mod_cast hnat
  have h1 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : ((n - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have h3 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  rw [← hfact]
  ring

private theorem rescale_exp_pow {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    PowerSeries.rescale a (PowerSeries.exp K) ^ k =
      PowerSeries.rescale ((k : K) * a) (PowerSeries.exp K) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul, rescale_zero_exp]
  | succ k ih =>
    rw [pow_succ, ih, rescale_exp_mul_rescale_exp,
      show (k : K) * a + a = ((k + 1 : ℕ) : K) * a by push_cast; ring]

private theorem constantCoeff_rescale_exp {K : Type*} [Field K] [CharZero K] (a : K) :
    PowerSeries.constantCoeff (PowerSeries.rescale a (PowerSeries.exp K)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_rescale]
  simp

private theorem derivative_rescale_exp {R : Type*} [CommRing R] [Algebra ℚ R] (a : R) :
    PowerSeries.derivative (PowerSeries.rescale a (PowerSeries.exp R)) =
      PowerSeries.C a * PowerSeries.rescale a (PowerSeries.exp R) := by
  rw [PowerSeries.rescale_eq_subst,
    PowerSeries.derivative_subst (PowerSeries.HasSubst.smul_X' a),
    PowerSeries.derivative_exp, Derivation.map_smul, PowerSeries.derivative_X,
    PowerSeries.smul_eq_C_mul (1 : PowerSeries R) a, mul_one, mul_comm]

/-! ### Lemma 2.4: commutator of `powerSeriesOp` with multiplication by `X` -/

private theorem iterate_derivative_X_mul {R : Type*} [CommRing R] (p : R[X]) :
    ∀ k : ℕ, derivative^[k] (X * p) =
      X * derivative^[k] p + (k : R) • derivative^[k - 1] p
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_mul p k,
      map_add, derivative_mul, derivative_X, one_mul, map_smul,
      Nat.add_sub_cancel]
    have hprev : derivative (derivative^[k] p) = derivative^[k + 1] p :=
      (Function.iterate_succ_apply' _ k p).symm
    cases k with
    | zero => simp [add_comm]
    | succ m =>
      have hm : derivative (derivative^[m] p) = derivative^[m + 1] p :=
        (Function.iterate_succ_apply' _ m p).symm
      rw [Nat.add_sub_cancel, hprev, hm]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel

private theorem powerSeriesOp_eq_sum_of_natDegree_le {R : Type*} [CommRing R]
    (S : PowerSeries R) (p : R[X]) (N : ℕ) (hN : p.natDegree ≤ N) :
    powerSeriesOp S p = ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff k S • derivative^[k] p := by
  rw [powerSeriesOp]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) ?_
  intro k _ hk
  rw [Finset.mem_range, not_lt] at hk
  rw [Polynomial.iterate_derivative_eq_zero hk, smul_zero]

/-- **Lemma 2.4**: `S(D) M_x - M_x S(D) = S'(D)` on
polynomials, `M_x` being multiplication by `x`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Lemma 2.4. -/
theorem powerSeriesOp_mul_X_sub {R : Type*} [CommRing R]
    (S : PowerSeries R) (p : R[X]) :
    powerSeriesOp S (X * p) - X * powerSeriesOp S p =
      powerSeriesOp (PowerSeries.derivative S) p := by
  let N := p.natDegree + 1
  have hXp : (X * p).natDegree ≤ N := by
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    exact natDegree_mul_le.trans (by omega)
  have hp : p.natDegree ≤ N := Nat.le_succ _
  rw [powerSeriesOp_eq_sum_of_natDegree_le S (X * p) N hXp,
    powerSeriesOp_eq_sum_of_natDegree_le S p N hp,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (N + 1),
      PowerSeries.coeff k S • derivative^[k] (X * p) -
        X * (PowerSeries.coeff k S • derivative^[k] p) =
      (PowerSeries.coeff k S * (k : R)) • derivative^[k - 1] p := by
    intro k _
    rw [iterate_derivative_X_mul, smul_add, mul_smul_comm, add_sub_cancel_left, smul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
  rw [powerSeriesOp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_derivative, Nat.cast_add, Nat.cast_one]

/-! ### Lemma 2.3: Appell operator representation of `2^n E_n((x + 1)/2)` -/

private theorem eval_powerSeriesOp_X_pow_rat (S : PowerSeries ℚ) (n : ℕ) (x : ℚ) :
    (powerSeriesOp S (X ^ n)).eval x =
      n.factorial * PowerSeries.coeff n (S * PowerSeries.rescale x (PowerSeries.exp ℚ)) := by
  simp only [powerSeriesOp, natDegree_X_pow, eval_finsetSum, iterate_derivative_X_pow_eq_C_mul,
    eval_smul, smul_eq_mul, eval_mul, eval_natCast, eval_pow, eval_X, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hfact : ((n - k).factorial : ℚ) * n.descFactorial k = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial (Finset.mem_range_succ_iff.mp hk)
  have hne : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfact]
  field_simp

private theorem taylor_one_add_taylor_neg_one_eq_zero (p : ℚ[X])
    (hp : taylor 1 p + taylor (-1) p = 0) : p = 0 := by
  by_contra hne
  have hlc : (taylor 1 p).leadingCoeff + (taylor (-1) p).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_taylor, leadingCoeff_taylor]
    intro h0
    exact (leadingCoeff_ne_zero.mpr hne) (by linarith)
  have hd := degree_add_eq_of_leadingCoeff_add_ne_zero hlc
  rw [degree_taylor, degree_taylor, max_self, hp, degree_zero] at hd
  exact (degree_ne_bot.mpr hne) hd.symm

/-- **Lemma 2.3** (corrected reading): with
`S(z) = 2e^z / (1 + e^{2z}) = e^z S_E(2z)`,
`2ⁿ E_n((x + 1)/2) = S(D)(xⁿ)`, and with `Δ = e^z - 1`,
`S = (2 + 2Δ)/(2 + 2Δ + Δ²) = ∑_k α_k Δ^k`. The paper prints
the denominator as `2 + e^{2D}`, which contradicts its own
`e^D S_E(2D)` and `2 + 2Δ + Δ²` (constant terms `2/3` versus
`1`); `1 + e^{2D}` is used.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Lemma 2.3. -/
theorem eulerPoly_half_appell :
    let S : PowerSeries ℚ := (2 * PowerSeries.exp ℚ) *
      (1 + PowerSeries.exp ℚ ^ 2)⁻¹
    let Δ : PowerSeries ℚ := PowerSeries.exp ℚ - 1
    (∀ n : ℕ, (2 : ℚ) ^ n • (eulerPoly n).comp (C (1 / 2) * (X + 1)) =
        powerSeriesOp S (X ^ n)) ∧
      S * (2 + 2 * Δ + Δ ^ 2) = 2 + 2 * Δ ∧
      S = (PowerSeries.mk eulerAlpha).subst Δ := by
  intro S Δ
  have hpoly : (2 : PowerSeries ℚ) + 2 * Δ + Δ ^ 2 = 1 + PowerSeries.exp ℚ ^ 2 := by
    dsimp only [Δ]
    ring
  have hconst_ne : PowerSeries.constantCoeff (1 + PowerSeries.exp ℚ ^ 2) ≠ 0 := by
    have hconst : PowerSeries.constantCoeff (1 + PowerSeries.exp ℚ ^ 2) = 2 := by
      simp only [map_add, map_one, map_pow, PowerSeries.constantCoeff_exp]
      norm_num
    rw [hconst]
    norm_num
  have hinv : (1 + PowerSeries.exp ℚ ^ 2)⁻¹ * (1 + PowerSeries.exp ℚ ^ 2) = 1 :=
    PowerSeries.inv_mul_cancel _ hconst_ne
  have hmul : S * (2 + 2 * Δ + Δ ^ 2) = 2 + 2 * Δ := by
    dsimp only [S]
    rw [hpoly, mul_assoc, hinv, mul_one]
    dsimp only [Δ]
    ring
  have hsubst : S = (PowerSeries.mk eulerAlpha).subst Δ := by
    have hΔ : PowerSeries.HasSubst Δ :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [Δ])
    have hgf := congrArg (PowerSeries.substAlgHom (R := ℚ) hΔ)
      eulerAlpha_gf_and_closed_form.1
    simp only [map_mul, map_add, map_pow, map_ofNat, PowerSeries.substAlgHom_X,
      PowerSeries.coe_substAlgHom] at hgf
    have hne : (2 : PowerSeries ℚ) + 2 * Δ + Δ ^ 2 ≠ 0 := by
      rw [hpoly]
      intro h0
      exact hconst_ne (by rw [h0, map_zero])
    exact mul_right_cancel₀ hne (hmul.trans hgf.symm)
  refine ⟨fun n => ?_, hmul, hsubst⟩
  have hSE : S * (PowerSeries.exp ℚ + PowerSeries.rescale (-1) (PowerSeries.exp ℚ)) = 2 := by
    have hEne : PowerSeries.exp ℚ ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.constantCoeff (R := ℚ)) h0
      simp at this
    apply mul_right_cancel₀ hEne
    have hEinv :
        PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) * PowerSeries.exp ℚ = 1 := by
      have := rescale_exp_mul_rescale_exp (-1 : ℚ) 1
      simpa [rescale_zero_exp] using this
    calc
      S * (PowerSeries.exp ℚ + PowerSeries.rescale (-1) (PowerSeries.exp ℚ)) *
          PowerSeries.exp ℚ
        = S * (1 + PowerSeries.exp ℚ ^ 2) := by
          rw [mul_assoc, add_mul, hEinv, sq, add_comm]
      _ = 2 * PowerSeries.exp ℚ := by
          rw [← hpoly, hmul]
          dsimp only [Δ]
          ring
  let P : ℚ[X] := (2 : ℚ) ^ n • (eulerPoly n).comp (C (1 / 2) * (X + 1))
  let Q : ℚ[X] := powerSeriesOp S (X ^ n)
  have hP : taylor 1 P + taylor (-1) P = (2 : ℚ) • X ^ n := by
    apply Polynomial.funext
    intro x
    have hsh := congrArg (eval (x / 2)) (eulerPoly_shift n)
    simp only [eval_add, taylor_eval, eval_smul, eval_pow, eval_X, smul_eq_mul] at hsh ⊢
    simp only [P, eval_smul, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one,
      smul_eq_mul]
    have h1 : (1 / 2 : ℚ) * (x + 1 + 1) = x / 2 + 1 := by ring
    have h2 : (1 / 2 : ℚ) * (x + -1 + 1) = x / 2 := by ring
    rw [h1, h2, ← mul_add, hsh, div_pow]
    have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
  have hQ : taylor 1 Q + taylor (-1) Q = (2 : ℚ) • X ^ n := by
    apply Polynomial.funext
    intro x
    simp only [Q, eval_add, taylor_eval, eval_powerSeriesOp_X_pow_rat, eval_smul, eval_pow,
      eval_X, smul_eq_mul]
    rw [← mul_add, ← map_add, ← mul_add]
    have hrx1 : PowerSeries.rescale (x + 1) (PowerSeries.exp ℚ) =
        PowerSeries.rescale x (PowerSeries.exp ℚ) * PowerSeries.exp ℚ := by
      simpa using (rescale_exp_mul_rescale_exp x 1).symm
    have hrxm : PowerSeries.rescale (x + -1) (PowerSeries.exp ℚ) =
        PowerSeries.rescale x (PowerSeries.exp ℚ) *
          PowerSeries.rescale (-1) (PowerSeries.exp ℚ) :=
      (rescale_exp_mul_rescale_exp x (-1)).symm
    rw [hrx1, hrxm, ← mul_add, mul_left_comm, hSE,
      show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.coeff_mul_C]
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hdiff : taylor 1 (P - Q) + taylor (-1) (P - Q) = 0 := by
    simp only [map_sub]
    linear_combination hP - hQ
  exact sub_eq_zero.mp (taylor_one_add_taylor_neg_one_eq_zero (P - Q) hdiff)

/-! ### Theorem 4.4: explicit formula for order-`α` Euler polynomials -/

private theorem eulerNumGenAux_stable (α : ℂ) (n f : ℕ) (h : n ≤ f) :
    eulerNumGenAux α f n = eulerNumGen α n := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    cases n with
    | zero => cases f <;> rfl
    | succ n =>
      cases f with
      | zero => omega
      | succ f =>
        simp only [eulerNumGen, eulerNumGenAux]
        rw [ih n (by omega) f (by omega), ih n (by omega) n (by omega)]
        congr 2
        apply Finset.sum_congr rfl
        intro k hk
        have hk' : k ≤ n := Finset.mem_range_succ_iff.mp hk
        rw [ih k (by omega) f (by omega), ih k (by omega) n hk']

private theorem eulerNumGen_succ (α : ℂ) (n : ℕ) :
    eulerNumGen α (n + 1) = -α * eulerNumGen α n + (α / 2) *
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℂ) * eulerNumGen α k *
        (((eulerPoly (n - k)).eval (0 : ℚ) : ℚ) : ℂ) := by
  rw [eulerNumGen, eulerNumGenAux]
  congr 2
  apply Finset.sum_congr rfl
  intro k hk
  rw [eulerNumGenAux_stable α k n (Finset.mem_range_succ_iff.mp hk)]

private theorem eulerPoly_eval_zero_egf_rat :
    (1 + PowerSeries.exp ℚ) *
      PowerSeries.mk (fun k => (eulerPoly k).eval (0 : ℚ) / (k.factorial : ℚ)) = 2 := by
  let S : PowerSeries ℚ := (2 * PowerSeries.exp ℚ) * (1 + PowerSeries.exp ℚ ^ 2)⁻¹
  let T : PowerSeries ℚ := 2 * (1 + PowerSeries.exp ℚ ^ 2)⁻¹
  have hEinv : PowerSeries.exp ℚ * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) = 1 := by
    have := rescale_exp_mul_rescale_exp (1 : ℚ) (-1 : ℚ)
    simpa [rescale_zero_exp] using this
  have hST : S * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) = T := by
    dsimp only [S, T]
    calc
      2 * PowerSeries.exp ℚ * (1 + PowerSeries.exp ℚ ^ 2)⁻¹ *
          PowerSeries.rescale (-1) (PowerSeries.exp ℚ)
        = 2 * (PowerSeries.exp ℚ * PowerSeries.rescale (-1) (PowerSeries.exp ℚ)) *
            (1 + PowerSeries.exp ℚ ^ 2)⁻¹ := by ring
      _ = 2 * (1 + PowerSeries.exp ℚ ^ 2)⁻¹ := by rw [hEinv, mul_one]
  have hTcoeff : ∀ n : ℕ,
      PowerSeries.coeff n (PowerSeries.rescale (1 / 2 : ℚ) T) =
        (eulerPoly n).eval (0 : ℚ) / (n.factorial : ℚ) := by
    intro n
    have h0 := congrArg (eval (-1 : ℚ)) (eulerPoly_half_appell.1 n)
    simp only [eval_smul, eval_comp, eval_mul, eval_C, eval_add, eval_X, eval_one,
      smul_eq_mul, eval_powerSeriesOp_X_pow_rat] at h0
    have harg : (1 / 2 : ℚ) * (-1 + 1) = 0 := by norm_num
    rw [harg, hST] at h0
    rw [PowerSeries.coeff_rescale, div_pow, one_pow]
    have hfact : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp
    linear_combination -h0
  have hTmk : PowerSeries.rescale (1 / 2 : ℚ) T =
      PowerSeries.mk (fun k => (eulerPoly k).eval (0 : ℚ) / (k.factorial : ℚ)) := by
    apply PowerSeries.ext
    intro n
    rw [hTcoeff, PowerSeries.coeff_mk]
  rw [← hTmk]
  have hconst_ne : PowerSeries.constantCoeff (1 + PowerSeries.exp ℚ ^ 2) ≠ 0 := by
    have hconst : PowerSeries.constantCoeff (1 + PowerSeries.exp ℚ ^ 2) = 2 := by
      simp only [map_add, map_one, map_pow, PowerSeries.constantCoeff_exp]
      norm_num
    rw [hconst]
    norm_num
  have hTmul : (1 + PowerSeries.exp ℚ ^ 2) * T = 2 := by
    dsimp only [T]
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hconst_ne, mul_one]
  have hres := congrArg (PowerSeries.rescale (1 / 2 : ℚ)) hTmul
  simp only [map_mul, map_add, map_one, map_pow, map_ofNat] at hres
  have hsq : PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ 2 = PowerSeries.exp ℚ := by
    rw [rescale_exp_pow]
    norm_num
  rw [hsq] at hres
  exact hres

private theorem eulerPoly_eval_zero_egf_complex :
    (1 + PowerSeries.exp ℂ) *
      PowerSeries.mk (fun k => (((eulerPoly k).eval (0 : ℚ) : ℚ) : ℂ) / (k.factorial : ℂ)) =
      2 := by
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) eulerPoly_eval_zero_egf_rat
  have hexp : PowerSeries.map (algebraMap ℚ ℂ) (PowerSeries.exp ℚ) = PowerSeries.exp ℂ := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_exp]
  have hmk : PowerSeries.map (algebraMap ℚ ℂ)
      (PowerSeries.mk (fun k => (eulerPoly k).eval (0 : ℚ) / (k.factorial : ℚ))) =
      PowerSeries.mk
        (fun k => (((eulerPoly k).eval (0 : ℚ) : ℚ) : ℂ) / (k.factorial : ℂ)) := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_map]
  simpa only [map_mul, map_add, map_one, map_ofNat, hexp, hmk] using h

private theorem coeff_pow_eq_zero_of_lt_two_mul {R : Type*} [CommRing R] (u : PowerSeries R)
    (h0 : PowerSeries.constantCoeff u = 0) (h1 : PowerSeries.coeff 1 u = 0) :
    ∀ k d : ℕ, d < 2 * k → PowerSeries.coeff d (u ^ k) = 0
  | 0, _, hd => absurd hd (Nat.not_lt_zero _)
  | k + 1, d, hd => by
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    by_cases hlt : p.1 < 2 * k
    · rw [coeff_pow_eq_zero_of_lt_two_mul u h0 h1 k p.1 hlt, zero_mul]
    · have hp2 : p.2 = 0 ∨ p.2 = 1 := by omega
      rcases hp2 with h2 | h2
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]
      · rw [h2, h1, mul_zero]

private theorem coeff_subst_mul_eq_sum {R : Type*} [CommRing R]
    (B u T : PowerSeries R)
    (h0 : PowerSeries.constantCoeff u = 0) (h1 : PowerSeries.coeff 1 u = 0)
    (n m : ℕ) (hm : n / 2 ≤ m) :
    PowerSeries.coeff n (B.subst u * T) =
      ∑ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k B * PowerSeries.coeff n (u ^ k * T) := by
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' h0
  rw [PowerSeries.coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 (B.subst u) * PowerSeries.coeff p.2 T =
        ∑ k ∈ Finset.range (m + 1),
          PowerSeries.coeff k B *
            (PowerSeries.coeff p.1 (u ^ k) * PowerSeries.coeff p.2 T) := by
    intro p hp
    have hp1 : p.1 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    rw [PowerSeries.coeff_subst' hu, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul, mul_assoc]
    · intro k hk
      by_contra hmem
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
      have hlt : p.1 < 2 * k := by omega
      have hzero : PowerSeries.coeff p.1 (u ^ k) = 0 :=
        coeff_pow_eq_zero_of_lt_two_mul u h0 h1 k p.1 hlt
      simp only [Function.mem_support, ne_eq, hzero, smul_zero, not_true_eq_false] at hk
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, PowerSeries.coeff_mul]

/-- **Theorem 4.4**: for every complex `α` and
`m ≥ ⌊n/2⌋`, `E_n^{(α)}(x) = ∑_{k=0}^m ((-1)^k / 2^{n+k})
(α + k - 1 choose k) ∑_{j=0}^{2k} (-1)^j (2k choose j)
(2x - α - k + j)ⁿ`, with
`(α + k - 1 choose k) = α(α + 1)⋯(α + k - 1)/k!`.

Source: Nouara Mokhtari, Rachid Boumahdi, and Farid
Bencherif, "Generalizations of Several Explicit Formulas
for Euler Polynomials", INTEGERS 25 (2025), Article A65, Theorem 4.4. -/
theorem eulerPolyGen_eq_sum (α : ℂ) (n m : ℕ)
    (hm : n / 2 ≤ m) :
    eulerPolyGen α n =
      ∑ k ∈ Finset.range (m + 1),
        C ((-1) ^ k / (2 : ℂ) ^ (n + k) *
            ((ascPochhammer ℂ k).eval α / (Nat.factorial k : ℂ))) *
          ∑ j ∈ Finset.range (2 * k + 1),
            C ((-1) ^ j * (Nat.choose (2 * k) j : ℂ)) *
              (C 2 * X + C ((j : ℂ) - α - k)) ^ n := by
  let b : ℕ → ℂ := fun k =>
    (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval α / (k.factorial : ℂ)
  let B : PowerSeries ℂ := PowerSeries.mk b
  let Eh : PowerSeries ℂ := PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ)
  let Emh : PowerSeries ℂ := PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ)
  let u : PowerSeries ℂ := PowerSeries.C (1 / 2 : ℂ) * (Emh - 2 + Eh)
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    simp only [u, Eh, Emh, map_mul, map_add, map_sub, map_ofNat, PowerSeries.constantCoeff_C,
      constantCoeff_rescale_exp]
    norm_num
  have hu1 : PowerSeries.coeff 1 u = 0 := by
    have hc2 : PowerSeries.coeff 1 (2 : PowerSeries ℂ) = 0 := by
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        PowerSeries.coeff_C]
      simp
    simp only [u, Eh, Emh, PowerSeries.coeff_C_mul, map_add, map_sub, hc2,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    norm_num
  have huSubst : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hBode : (1 + PowerSeries.X) * PowerSeries.derivative B = -PowerSeries.C α * B := by
    apply PowerSeries.ext
    intro k
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, neg_mul, map_neg,
      PowerSeries.coeff_C_mul]
    cases k with
    | zero =>
      simp only [B, PowerSeries.coeff_zero_X_mul, add_zero, zero_add, Nat.cast_zero,
        PowerSeries.coeff_mk, b, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero,
        Nat.cast_one, div_one, ascPochhammer_one, ascPochhammer_zero, eval_X, eval_one,
        neg_mul, one_mul, mul_one]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [B, PowerSeries.coeff_mk, b, ascPochhammer_succ_eval, Nat.factorial_succ,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hf1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hf2 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hf3 : ((k : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      field_simp
      ring
  let F : PowerSeries ℂ := B.subst u
  let G : PowerSeries ℂ := PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) * F
  have hEh_Emh : Eh * Emh = 1 := by
    dsimp only [Eh, Emh]
    rw [rescale_exp_mul_rescale_exp]
    have h0 : (1 / 2 : ℂ) + -1 / 2 = 0 := by norm_num
    rw [h0, rescale_zero_exp]
  have hEh_sq : Eh * Eh = PowerSeries.exp ℂ := by
    dsimp only [Eh]
    rw [rescale_exp_mul_rescale_exp]
    have h1 : (1 / 2 : ℂ) + 1 / 2 = 1 := by norm_num
    rw [h1, PowerSeries.rescale_one]
    rfl
  have h1u : 1 + u = PowerSeries.C (1 / 2 : ℂ) * (Emh + Eh) := by
    dsimp only [u]
    have hC2 : PowerSeries.C (1 / 2 : ℂ) * 2 = 1 := by
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        ← map_mul]
      norm_num
    linear_combination -hC2
  have hdu : PowerSeries.derivative u = PowerSeries.C (1 / 4 : ℂ) * (Eh - Emh) := by
    dsimp only [u, Eh, Emh]
    rw [PowerSeries.derivative.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      smul_eq_mul, map_add, map_sub,
      show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
      PowerSeries.derivative_C, sub_zero, derivative_rescale_exp, derivative_rescale_exp]
    have h1 : PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (-1 / 2 : ℂ) =
        -PowerSeries.C (1 / 4 : ℂ) := by
      rw [← map_mul, ← map_neg]
      norm_num
    have h2 : PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (1 / 2 : ℂ) =
        PowerSeries.C (1 / 4 : ℂ) := by
      rw [← map_mul]
      norm_num
    calc
      PowerSeries.C (1 / 2 : ℂ) *
          (PowerSeries.C (-1 / 2 : ℂ) * PowerSeries.rescale (-1 / 2) (PowerSeries.exp ℂ) +
            PowerSeries.C (1 / 2 : ℂ) * PowerSeries.rescale (1 / 2) (PowerSeries.exp ℂ))
        = (PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (-1 / 2 : ℂ)) *
            PowerSeries.rescale (-1 / 2) (PowerSeries.exp ℂ) +
          (PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (1 / 2 : ℂ)) *
            PowerSeries.rescale (1 / 2) (PowerSeries.exp ℂ) := by ring
      _ = PowerSeries.C (1 / 4 : ℂ) *
            (PowerSeries.rescale (1 / 2) (PowerSeries.exp ℂ) -
              PowerSeries.rescale (-1 / 2) (PowerSeries.exp ℂ)) := by
          rw [h1, h2]
          ring
  have hFode : (1 + u) * PowerSeries.derivative F =
      -PowerSeries.C α * PowerSeries.derivative u * F := by
    have hsub := congrArg (PowerSeries.substAlgHom (R := ℂ) huSubst) hBode
    have hCsub : PowerSeries.substAlgHom (R := ℂ) huSubst (PowerSeries.C α) =
        PowerSeries.C α := AlgHom.commutes (PowerSeries.substAlgHom (R := ℂ) huSubst) α
    simp only [map_mul, map_add, map_one, map_neg, PowerSeries.substAlgHom_X, hCsub,
      PowerSeries.coe_substAlgHom] at hsub
    dsimp only [F]
    rw [PowerSeries.derivative_subst huSubst, ← mul_assoc, hsub]
    ring
  have hGode : (1 + PowerSeries.exp ℂ) * PowerSeries.derivative G =
      -PowerSeries.C α * PowerSeries.exp ℂ * G := by
    have hdG : PowerSeries.derivative G =
        PowerSeries.C (-α / 2 : ℂ) * G +
          PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) * PowerSeries.derivative F := by
      dsimp only [G]
      rw [PowerSeries.derivative.leibniz, derivative_rescale_exp]
      simp only [smul_eq_mul]
      ring
    have h1uG : (1 + u) * PowerSeries.derivative G =
        PowerSeries.C (-α / 2 : ℂ) * Eh * G := by
      rw [hdG, mul_add]
      have hterm : (1 + u) * (PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) *
          PowerSeries.derivative F) = -PowerSeries.C α * PowerSeries.derivative u * G := by
        dsimp only [G]
        calc
          (1 + u) * (PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) *
              PowerSeries.derivative F)
            = PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) *
                ((1 + u) * PowerSeries.derivative F) := by ring
          _ = PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) *
                (-PowerSeries.C α * PowerSeries.derivative u * F) := by rw [hFode]
          _ = -PowerSeries.C α * PowerSeries.derivative u *
                (PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ) * F) := by ring
      rw [hterm, h1u, hdu]
      have hc1 : PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (-α / 2 : ℂ) =
          PowerSeries.C (-α / 4 : ℂ) := by
        rw [← map_mul]; congr 1; ring
      have hc2 : PowerSeries.C α * PowerSeries.C (1 / 4 : ℂ) =
          PowerSeries.C (α / 4 : ℂ) := by
        rw [← map_mul]; congr 1; ring
      have hc3 : PowerSeries.C (-α / 4 : ℂ) + PowerSeries.C (α / 4 : ℂ) = 0 := by
        have h0 : (-α / 4 : ℂ) + α / 4 = 0 := by ring
        rw [← map_add, h0, map_zero]
      have hc4 : PowerSeries.C (-α / 4 : ℂ) - PowerSeries.C (α / 4 : ℂ) =
          PowerSeries.C (-α / 2 : ℂ) := by
        rw [← map_sub]; congr 1; ring
      calc
        PowerSeries.C (1 / 2 : ℂ) * (Emh + Eh) * (PowerSeries.C (-α / 2 : ℂ) * G) +
            -(PowerSeries.C α) * (PowerSeries.C (1 / 4 : ℂ) * (Eh - Emh)) * G
          = ((PowerSeries.C (1 / 2 : ℂ) * PowerSeries.C (-α / 2 : ℂ)) * (Emh + Eh) -
              (PowerSeries.C α * PowerSeries.C (1 / 4 : ℂ)) * (Eh - Emh)) * G := by ring
        _ = ((PowerSeries.C (-α / 4 : ℂ) + PowerSeries.C (α / 4 : ℂ)) * Emh +
              (PowerSeries.C (-α / 4 : ℂ) - PowerSeries.C (α / 4 : ℂ)) * Eh) * G := by
            rw [hc1, hc2]; ring
        _ = PowerSeries.C (-α / 2 : ℂ) * Eh * G := by
            rw [hc3, hc4, zero_mul, zero_add]
    have h2Eh : (2 * Eh) * (1 + u) = 1 + PowerSeries.exp ℂ := by
      rw [h1u]
      have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (1 / 2 : ℂ) = 1 := by
        rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          ← map_mul]
        norm_num
      calc
        2 * Eh * (PowerSeries.C (1 / 2 : ℂ) * (Emh + Eh))
          = (2 * PowerSeries.C (1 / 2 : ℂ)) * (Eh * Emh + Eh * Eh) := by ring
        _ = 1 + PowerSeries.exp ℂ := by rw [hC2, one_mul, hEh_Emh, hEh_sq]
    have h2EhR : (2 * Eh) * (PowerSeries.C (-α / 2 : ℂ) * Eh) =
        -PowerSeries.C α * PowerSeries.exp ℂ := by
      have hC2 : (2 : PowerSeries ℂ) * PowerSeries.C (-α / 2 : ℂ) = -PowerSeries.C α := by
        rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          ← map_mul, ← map_neg]
        congr 1; ring
      calc
        2 * Eh * (PowerSeries.C (-α / 2 : ℂ) * Eh)
          = (2 * PowerSeries.C (-α / 2 : ℂ)) * (Eh * Eh) := by ring
        _ = -PowerSeries.C α * PowerSeries.exp ℂ := by rw [hC2, hEh_sq]
    calc
      (1 + PowerSeries.exp ℂ) * PowerSeries.derivative G
        = (2 * Eh) * ((1 + u) * PowerSeries.derivative G) := by rw [← mul_assoc, h2Eh]
      _ = (2 * Eh) * (PowerSeries.C (-α / 2 : ℂ) * Eh * G) := by rw [h1uG]
      _ = -PowerSeries.C α * PowerSeries.exp ℂ * G := by rw [← mul_assoc, h2EhR]
  let E0 : PowerSeries ℂ :=
    PowerSeries.mk (fun k => (((eulerPoly k).eval (0 : ℚ) : ℚ) : ℂ) / (k.factorial : ℂ))
  have hGrec : PowerSeries.derivative G =
      -PowerSeries.C α * G + PowerSeries.C (α / 2 : ℂ) * (G * E0) := by
    have hne : (1 + PowerSeries.exp ℂ : PowerSeries ℂ) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.constantCoeff (R := ℂ)) h0
      simp only [map_add, map_one, map_zero, PowerSeries.constantCoeff_exp] at this
      norm_num at this
    apply mul_left_cancel₀ hne
    have hC2 : PowerSeries.C (α / 2 : ℂ) * 2 = PowerSeries.C α := by
      rw [show (2 : PowerSeries ℂ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
        ← map_mul]
      congr 1; ring
    calc
      (1 + PowerSeries.exp ℂ) * PowerSeries.derivative G
        = -PowerSeries.C α * PowerSeries.exp ℂ * G := hGode
      _ = (1 + PowerSeries.exp ℂ) * (-PowerSeries.C α * G) +
            PowerSeries.C α * G := by ring
      _ = (1 + PowerSeries.exp ℂ) * (-PowerSeries.C α * G) +
            PowerSeries.C (α / 2 : ℂ) * (G * ((1 + PowerSeries.exp ℂ) * E0)) := by
          rw [eulerPoly_eval_zero_egf_complex]
          calc
            (1 + PowerSeries.exp ℂ) * (-PowerSeries.C α * G) + PowerSeries.C α * G
              = (1 + PowerSeries.exp ℂ) * (-PowerSeries.C α * G) +
                  (PowerSeries.C (α / 2 : ℂ) * 2) * G := by rw [hC2]
            _ = _ := by ring
      _ = (1 + PowerSeries.exp ℂ) *
            (-PowerSeries.C α * G + PowerSeries.C (α / 2 : ℂ) * (G * E0)) := by ring
  have hGcoeff : ∀ k : ℕ, (k.factorial : ℂ) * PowerSeries.coeff k G = eulerNumGen α k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have hF0 : PowerSeries.constantCoeff F = 1 := by
          dsimp only [F]
          rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' huSubst,
            finsum_eq_single _ 0]
          · simp [B, b]
          · intro d hd
            have hlt : 0 < 2 * d := by omega
            have hz : PowerSeries.coeff 0 (u ^ d) = 0 :=
              coeff_pow_eq_zero_of_lt_two_mul u hu0 hu1 d 0 hlt
            simp [hz]
        simp only [Nat.factorial_zero, Nat.cast_one,
          PowerSeries.coeff_zero_eq_constantCoeff, G, map_mul, constantCoeff_rescale_exp, hF0,
          mul_one]
        rfl
      | succ k =>
        have hstep := congrArg (PowerSeries.coeff k) hGrec
        rw [PowerSeries.coeff_derivative, map_add, neg_mul, map_neg, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_C_mul] at hstep
        rw [PowerSeries.coeff_mul k G E0,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hstep
        rw [eulerNumGen_succ]
        have hlhs : ((k + 1).factorial : ℂ) * PowerSeries.coeff (k + 1) G =
            (k.factorial : ℂ) * (PowerSeries.coeff (k + 1) G * ((k : ℂ) + 1)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
        rw [hlhs, hstep, mul_add, mul_neg, mul_left_comm (k.factorial : ℂ) α,
          ih k (Nat.lt_succ_self k), ← neg_mul, mul_left_comm (k.factorial : ℂ) (α / 2),
          Finset.mul_sum]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ k := Finset.mem_range_succ_iff.mp hj
        simp only [E0, PowerSeries.coeff_mk]
        have hfact : (j.factorial : ℂ) * ((k - j).factorial : ℂ) * (k.choose j : ℂ) =
            (k.factorial : ℂ) := by
          have hnat : j.factorial * (k - j).factorial * k.choose j = k.factorial := by
            have := Nat.choose_mul_factorial_mul_factorial hle
            linarith
          exact_mod_cast hnat
        have hjne : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hkj : ((k - j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hG_j : PowerSeries.coeff j G = eulerNumGen α j / (j.factorial : ℂ) := by
          rw [← ih j (by omega)]
          field_simp
        rw [hG_j, ← hfact]
        field_simp
  let _ : Infinite ℂ := Infinite.of_injective (fun k : ℕ => (k : ℂ)) Nat.cast_injective
  apply Polynomial.funext
  intro x
  have hL : (eulerPolyGen α n).eval x =
      (n.factorial : ℂ) *
        PowerSeries.coeff n (G * PowerSeries.rescale x (PowerSeries.exp ℂ)) := by
    simp only [eulerPolyGen, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
    have hfact : (k.factorial : ℂ) * ((n - k).factorial : ℂ) * (n.choose k : ℂ) =
        (n.factorial : ℂ) := by
      have hnat : k.factorial * (n - k).factorial * n.choose k = n.factorial := by
        have := Nat.choose_mul_factorial_mul_factorial hle
        linarith
      exact_mod_cast hnat
    have hk1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk2 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hGk : PowerSeries.coeff k G = eulerNumGen α k / (k.factorial : ℂ) := by
      rw [← hGcoeff k]
      field_simp
    rw [hGk, ← hfact]
    field_simp
  rw [hL]
  have hGx : G * PowerSeries.rescale x (PowerSeries.exp ℂ) =
      B.subst u * PowerSeries.rescale (x - α / 2) (PowerSeries.exp ℂ) := by
    dsimp only [G, F]
    rw [mul_comm (PowerSeries.rescale (-α / 2 : ℂ) (PowerSeries.exp ℂ)) (B.subst u), mul_assoc,
      rescale_exp_mul_rescale_exp, show (-α / 2 : ℂ) + x = x - α / 2 by ring]
  rw [hGx, coeff_subst_mul_eq_sum B u _ hu0 hu1 n m hm, Finset.mul_sum]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu_fac : u = PowerSeries.C (1 / 2 : ℂ) * (Emh * (1 - Eh) ^ 2) := by
    dsimp only [u]
    have h1 : Emh * (1 - Eh) ^ 2 = Emh - 2 + Eh := by
      calc
        Emh * (1 - Eh) ^ 2 = Emh - 2 * (Eh * Emh) + (Eh * Emh) * Eh := by ring
        _ = Emh - 2 + Eh := by rw [hEh_Emh]; ring
    rw [h1]
  have huk : u ^ k = PowerSeries.C ((1 / 2 : ℂ) ^ k) *
      ∑ j ∈ Finset.range (2 * k + 1),
        PowerSeries.C ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) *
          PowerSeries.rescale (((j : ℂ) - k) / 2) (PowerSeries.exp ℂ) := by
    rw [hu_fac, mul_pow, mul_pow, ← map_pow, ← pow_mul]
    have hbin : (1 - Eh) ^ (2 * k) =
        ∑ j ∈ Finset.range (2 * k + 1),
          PowerSeries.C ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) * Eh ^ j := by
      have := add_pow (-Eh) (1 : PowerSeries ℂ) (2 * k)
      rw [show -Eh + 1 = 1 - Eh by ring] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow]
      have hC : PowerSeries.C ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) =
          (-1 : PowerSeries ℂ) ^ j * ((2 * k).choose j : PowerSeries ℂ) := by
        simp [map_mul, map_pow]
      rw [hC]
      ring
    rw [hbin, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpow : Emh ^ k * Eh ^ j =
        PowerSeries.rescale (((j : ℂ) - k) / 2) (PowerSeries.exp ℂ) := by
      dsimp only [Emh, Eh]
      rw [rescale_exp_pow, rescale_exp_pow, rescale_exp_mul_rescale_exp,
        show (k : ℂ) * (-1 / 2) + (j : ℂ) * (1 / 2) = ((j : ℂ) - k) / 2 by ring]
    calc
      Emh ^ k * (PowerSeries.C ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) * Eh ^ j)
        = PowerSeries.C ((-1 : ℂ) ^ j * ((2 * k).choose j : ℂ)) * (Emh ^ k * Eh ^ j) := by ring
      _ = _ := by rw [hpow]
  rw [huk, mul_assoc, Finset.sum_mul, PowerSeries.coeff_C_mul, map_sum, PowerSeries.coeff_mk]
  simp only [b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, rescale_exp_mul_rescale_exp, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have harg : (((j : ℂ) - k) / 2 + (x - α / 2)) ^ n =
      (2 * x + ((j : ℂ) - α - k)) ^ n / (2 : ℂ) ^ n := by
    rw [← div_pow]
    congr 1
    ring
  rw [harg, pow_add, div_pow, one_pow]
  have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hfk : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

end MathlibExt.NumberTheory.EulerPolynomialFormulasWanted
