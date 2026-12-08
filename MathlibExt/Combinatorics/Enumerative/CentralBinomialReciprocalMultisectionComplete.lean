/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Nat.Choose.Central
public import MathlibExt.Combinatorics.Enumerative.CentralBinomialReciprocalLinearMultisection
public import MathlibExt.Combinatorics.Enumerative.CentralBinomialReciprocalMultisection
public import MathlibExt.Combinatorics.Enumerative.CentralBinomialReciprocalSquaredMultisection
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multisections of reciprocal central binomial series

Statements and proofs from Rimer Zurita, *Elementary Functions Associated with Series Involving
Reciprocals of Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024),
Article 24.6.8.

For `m ≥ 1` and `|x| < 4^m` the series `H_m(x) = ∑_{k ≥ 0} x^k / binom(2mk, mk)`,
`L_m(x) = ∑_{k ≥ 1} x^k / (k binom(2mk, mk))` and `K_m(x) = ∑_{k ≥ 1} x^k / (k² binom(2mk, mk))`
are expressed through `H = H_1`, `L = L_1`, `K = K_1` at the points `w^j x^{1/m}`, where
`w = e^{2πi/m}` and `x^{1/m}` is the principal complex root (any `m`-th root gives the same sum).

Lemmas 5 and 6 are antiderivative formulas for `x^l H(x)` and `x^{l-1/2} H(x)`, stated on the real
interval `0 < x < 4` with the paper's polynomials `Q_l`, `S_l` and constants `C_l` (Definitions 1
and 3, by their coefficient recursions); `P_l` and `T_{l-1}` are pinned by their defining
integrals as the polynomial solutions of `2(4 - x) P_l' = 8x^l - Q_l`, `P_l(0) = 0` and
`(4 - x)(2x T_{l-1}' + T_{l-1}) = 8x^l - S_l` (both unique).
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

/-- **Closed form of the reciprocal central binomial series.** For every real number $x$, let
$$
H(x) = \frac{4\sqrt{x}\,\arcsin(\sqrt{x}/2)}{(4 - x)\sqrt{4 - x}} + \frac{4}{4 - x}.
$$
The formula is meant for $0 \le x < 4$, where by the paper
$H(x) = \sum_{n \ge 0} x^n / \binom{2n}{n}$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Section 2. -/
noncomputable def centralBinomReciprocalH (x : ℝ) : ℝ :=
  4 * √x * Real.arcsin (√x / 2) / ((4 - x) * √(4 - x)) + 4 / (4 - x)

/-- **The closed form $H$ equals $1$ at $0$.** The function
$H(x) = \frac{4\sqrt{x}\,\arcsin(\sqrt{x}/2)}{(4 - x)\sqrt{4 - x}} + \frac{4}{4 - x}$ of a real
variable satisfies $H(0) = 1$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Section 2. -/
theorem centralBinomReciprocalH_zero : centralBinomReciprocalH 0 = 1 := by
  norm_num [centralBinomReciprocalH]

/-- **Coefficients of Zurita's Q-polynomials.** For natural numbers $l \ge 1$ and $k$, the rational
number $q_k = q_{l,k}$ is given by $q_l = -4/l$, by $q_k = \frac{4k + 6}{k} q_{k+1}$ for
$1 \le k < l$, by $q_0 = -12 q_1$, and by $q_k = 0$ for $k > l$. These are the coefficients of
Zurita's polynomial $Q_l$. For $l = 0$ the definition gives $q_{0,k} = 0$ for every $k$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
def arcsinAntiderivQCoeff (l k : ℕ) : ℚ :=
  if l < k then 0
  else if k = 0 then -12 * ((-4 / l) * ∏ i ∈ Finset.Ico 1 l, ((4 * i + 6 : ℚ) / i))
  else (-4 / l) * ∏ i ∈ Finset.Ico k l, ((4 * i + 6 : ℚ) / i)

/-- **Leading coefficient of a Q-polynomial.** For every natural number $l \ge 1$, the coefficient
$q_l = q_{l,l}$ of $x^l$ in Zurita's polynomial $Q_l$ equals $-4/l$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
theorem arcsinAntiderivQCoeff_self {l : ℕ} (hl : 1 ≤ l) : arcsinAntiderivQCoeff l l = -4 / l := by
  simp [arcsinAntiderivQCoeff, show l ≠ 0 by omega]

/-- **Recursion for the coefficients of a Q-polynomial.** Write $q_k = q_{l,k}$ for the coefficient
of $x^k$ in Zurita's polynomial $Q_l$. For all natural numbers $k$ and $l$ with $1 \le k < l$,
$$q_k = \frac{4k + 6}{k}\, q_{k+1}.$$

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
theorem arcsinAntiderivQCoeff_of_lt {l k : ℕ} (hk : 1 ≤ k) (hkl : k < l) :
    arcsinAntiderivQCoeff l k = (4 * k + 6) / k * arcsinAntiderivQCoeff l (k + 1) := by
  simp only [arcsinAntiderivQCoeff, show ¬ l < k by omega, show ¬ l < k + 1 by omega,
    show k ≠ 0 by omega, show k + 1 ≠ 0 by omega, ↓reduceIte,
    Finset.prod_eq_prod_Ico_succ_bot hkl]
  ring

/-- **Constant coefficient of a Q-polynomial.** For every natural number $l \ge 1$, the constant
coefficient $q_0$ and the coefficient $q_1$ of $x$ in Zurita's polynomial $Q_l$ satisfy
$q_0 = -12 q_1$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
theorem arcsinAntiderivQCoeff_zero {l : ℕ} (hl : 1 ≤ l) :
    arcsinAntiderivQCoeff l 0 = -12 * arcsinAntiderivQCoeff l 1 := by
  simp [arcsinAntiderivQCoeff, show ¬ l < 1 by omega]

/-- **Zurita's Q-polynomials.** For a natural number $l \ge 1$, $Q_l$ is the polynomial with
rational coefficients $Q_l(x) = \sum_{i=0}^{l} q_i x^i$, where $q_l = -4/l$,
$q_i = \frac{4i + 6}{i} q_{i+1}$ for $1 \le i < l$, and $q_0 = -12 q_1$. For $l = 0$ it is the
constant polynomial $Q_0 = 8$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
noncomputable def arcsinAntiderivQ (l : ℕ) : ℚ[X] :=
  if l = 0 then C 8 else ∑ k ∈ Finset.range (l + 1), C (arcsinAntiderivQCoeff l k) * X ^ k

/-- **Zurita's arcsine antiderivative constants.** For a natural number $l \ge 1$, the rational
constant $C_l$ is $C_l = -q_0/2$, where $q_0$ is the constant coefficient of Zurita's polynomial
$Q_l$. For $l = 0$ it is $C_0 = -4$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1. -/
def arcsinAntiderivC (l : ℕ) : ℚ :=
  if l = 0 then -4 else -arcsinAntiderivQCoeff l 0 / 2

/-- **The first two arcsine antiderivative constants.** Zurita's constants satisfy $C_1 = -24$
and $C_2 = -120$, as in Table 1 of the paper.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 1 and Table 1. -/
theorem arcsinAntiderivC_one_two : arcsinAntiderivC 1 = -24 ∧ arcsinAntiderivC 2 = -120 := by
  constructor <;> norm_num [arcsinAntiderivC, arcsinAntiderivQCoeff, Finset.prod_Ico_succ_top]

/-- **Coefficients of Zurita's polynomial $S_l$.** For natural numbers $l$ and $k$, the rational
number $s_k$ (which depends on $l$) is $0$ when $k > l$, and when $k \le l$ it is
$s_k = \frac{8}{1 - 2l} \prod_{i=k}^{l-1} \frac{8(i + 1)}{2i - 1}$. Equivalently, $s_l = 8/(1 - 2l)$
and $s_k = \frac{8(k + 1)}{2k - 1} s_{k+1}$ for $0 \le k < l$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 3. -/
def arcsinAntiderivSCoeff (l k : ℕ) : ℚ :=
  if l < k then 0
  else 8 / (1 - 2 * l) * ∏ i ∈ Finset.Ico k l, (8 * ((i : ℚ) + 1) / (2 * i - 1))

/-- **Leading coefficient of an S-polynomial.** For every natural number $l$, the coefficient
$s_l = s_{l,l}$ of $x^l$ in Zurita's polynomial $S_l$ equals $8/(1 - 2l)$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 3. -/
theorem arcsinAntiderivSCoeff_self (l : ℕ) : arcsinAntiderivSCoeff l l = 8 / (1 - 2 * l) := by
  simp [arcsinAntiderivSCoeff]

/-- **Recursion for the coefficients of an S-polynomial.** Write $s_k = s_{l,k}$ for the
coefficient of $x^k$ in Zurita's polynomial $S_l$. For all natural numbers $k$ and $l$ with
$k < l$,
$$s_k = \frac{8(k + 1)}{2k - 1}\, s_{k+1}.$$

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 3. -/
theorem arcsinAntiderivSCoeff_of_lt {l k : ℕ} (hkl : k < l) :
    arcsinAntiderivSCoeff l k =
      8 * ((k : ℚ) + 1) / (2 * k - 1) * arcsinAntiderivSCoeff l (k + 1) := by
  simp only [arcsinAntiderivSCoeff, show ¬ l < k by omega, show ¬ l < k + 1 by omega,
    ↓reduceIte, Finset.prod_eq_prod_Ico_succ_bot hkl]
  ring

/-- **Zurita's S-polynomials.** For a natural number $l$, $S_l$ is the polynomial with rational
coefficients $S_l(x) = \sum_{i=0}^{l} s_i x^i$, where $s_l = 8/(1 - 2l)$ and
$s_i = \frac{8(i + 1)}{2i - 1} s_{i+1}$ for $0 \le i < l$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Definition 3. -/
noncomputable def arcsinAntiderivS (l : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (l + 1), C (arcsinAntiderivSCoeff l k) * X ^ k

/-! ### Auxiliary polynomial ODEs and calculus lemmas -/

private theorem coeff_arcsinAntiderivQ {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    (arcsinAntiderivQ l).coeff k = arcsinAntiderivQCoeff l k := by
  rw [arcsinAntiderivQ, ite_eq_right (by omega)]
  change (lcoeff ℚ k) (∑ i ∈ Finset.range (l + 1), C (arcsinAntiderivQCoeff l i) * X ^ i) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hkl : k ≤ l
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero]
    · simp [arcsinAntiderivQCoeff, show l < k by omega]
    · intro b hb; have : b < l + 1 := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]

private theorem coeff_arcsinAntiderivS (l k : ℕ) :
    (arcsinAntiderivS l).coeff k = arcsinAntiderivSCoeff l k := by
  rw [arcsinAntiderivS]
  change (lcoeff ℚ k) (∑ i ∈ Finset.range (l + 1), C (arcsinAntiderivSCoeff l i) * X ^ i) = _
  rw [map_sum]
  simp only [lcoeff_apply, coeff_C_mul_X_pow]
  by_cases hkl : k ≤ l
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hk; exfalso; exact hk (Finset.mem_range.mpr (by omega))
  · rw [Finset.sum_eq_zero]
    · simp [arcsinAntiderivSCoeff, show l < k by omega]
    · intro b hb; have : b < l + 1 := Finset.mem_range.mp hb
      simp [show k ≠ b by omega]

private theorem arcsinAntiderivQ_ode {l : ℕ} (hl : 1 ≤ l) :
    C (arcsinAntiderivC l) * (C 4 - X) + 2 * arcsinAntiderivQ l +
      X * (C 4 - X) * derivative (arcsinAntiderivQ l) = 4 * X ^ (l + 1) := by
  have hQ_eq : C (arcsinAntiderivC l) * (C 4 - X) + 2 * arcsinAntiderivQ l +
      X * (C 4 - X) * derivative (arcsinAntiderivQ l) =
      C (4 * arcsinAntiderivC l) - C (arcsinAntiderivC l) * X + 2 * arcsinAntiderivQ l +
      4 * (X * derivative (arcsinAntiderivQ l)) - X ^ 2 * derivative (arcsinAntiderivQ l) := by
    simp only [map_mul, map_ofNat]; ring
  rw [hQ_eq]
  ext k
  have hC : arcsinAntiderivC l = -arcsinAntiderivQCoeff l 0 / 2 := by
    simp [arcsinAntiderivC, show l ≠ 0 by omega]
  have hX2 : (X ^ 2 * derivative (arcsinAntiderivQ l)).coeff k =
      if 2 ≤ k then ((k - 1 : ℕ) : ℚ) * (arcsinAntiderivQ l).coeff (k - 1) else 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hk
    · rw [coeff_derivative, show k - 2 + 1 = k - 1 by omega]
      have hcast : ((k - 2 : ℕ) : ℚ) + 1 = ((k - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show k - 2 + 1 = k - 1 by omega)
      rw [hcast]; ring
    · rfl
  have hX1 : (X * derivative (arcsinAntiderivQ l)).coeff k =
      (k : ℚ) * (arcsinAntiderivQ l).coeff k := by
    cases k with
    | zero => simp
    | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have hCX : (C (arcsinAntiderivC l) * X).coeff k = if k = 1 then arcsinAntiderivC l else 0 := by
    simpa [pow_one] using coeff_C_mul_X_pow (arcsinAntiderivC l) 1 k
  have h4X : (4 * X ^ (l + 1) : ℚ[X]).coeff k = if k = l + 1 then 4 else 0 := by
    rw [show (4 : ℚ[X]) = C 4 from rfl, coeff_C_mul_X_pow]
  rw [coeff_sub, coeff_add, coeff_add, coeff_sub, coeff_C, hCX, coeff_ofNat_mul, coeff_ofNat_mul,
    hX1, hX2, h4X]
  simp only [coeff_arcsinAntiderivQ hl]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hC]; ring
  rcases eq_or_ne k 1 with rfl | hk1
  · simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show ¬ (2 : ℕ) ≤ 1 by omega, Nat.cast_one,
      one_mul, sub_zero, zero_sub, show (1 : ℕ) ≠ l + 1 by omega]
    rw [hC, arcsinAntiderivQCoeff_zero hl]
    ring
  have hk2 : 2 ≤ k := by omega
  simp only [hk0, hk1, hk2, ↓reduceIte, sub_zero]
  by_cases hkl : k ≤ l
  · have hne : k ≠ l + 1 := by omega
    rw [ite_eq_right hne]
    have hrec := arcsinAntiderivQCoeff_of_lt (l := l) (k := k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at hrec
    have hk1_ne : ((k - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
    have hmul : ((k - 1 : ℕ) : ℚ) * arcsinAntiderivQCoeff l (k - 1) =
        (4 * ((k - 1 : ℕ) : ℚ) + 6) * arcsinAntiderivQCoeff l k := by
      rw [hrec]; field_simp
    have hk_cast : (k : ℚ) = ((k - 1 : ℕ) : ℚ) + 1 := by
      exact_mod_cast (show k = k - 1 + 1 by omega)
    rw [hk_cast]
    linarith
  · by_cases hkeq : k = l + 1
    · subst k
      rw [ite_eq_left rfl, show l + 1 - 1 = l by omega]
      have hgt : arcsinAntiderivQCoeff l (l + 1) = 0 := by
        simp [arcsinAntiderivQCoeff]
      rw [hgt, arcsinAntiderivQCoeff_self hl]
      have hl_ne : (l : ℚ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
      field_simp; ring
    · rw [ite_eq_right hkeq]
      have h1 : arcsinAntiderivQCoeff l k = 0 := by
        simp [arcsinAntiderivQCoeff, show l < k by omega]
      have h2 : arcsinAntiderivQCoeff l (k - 1) = 0 := by
        simp [arcsinAntiderivQCoeff, show l < k - 1 by omega]
      rw [h1, h2]; ring

private theorem arcsinAntiderivS_ode (l : ℕ) :
    arcsinAntiderivS l + 2 * (C 4 - X) * derivative (arcsinAntiderivS l) = 8 * X ^ l := by
  have hS_eq : arcsinAntiderivS l + 2 * (C 4 - X) * derivative (arcsinAntiderivS l) =
      arcsinAntiderivS l + 8 * derivative (arcsinAntiderivS l) -
        2 * (X * derivative (arcsinAntiderivS l)) := by
    rw [show (C 4 : ℚ[X]) = 4 from rfl]; ring
  rw [hS_eq]
  ext k
  have hX1 : (X * derivative (arcsinAntiderivS l)).coeff k =
      (k : ℚ) * (arcsinAntiderivS l).coeff k := by
    cases k with
    | zero => simp
    | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  have h8X : (8 * X ^ l : ℚ[X]).coeff k = if k = l then 8 else 0 := by
    rw [show (8 : ℚ[X]) = C 8 from rfl, coeff_C_mul_X_pow]
  rw [coeff_sub, coeff_add, coeff_ofNat_mul, coeff_ofNat_mul, coeff_derivative, hX1, h8X]
  simp only [coeff_arcsinAntiderivS]
  by_cases hkl : k < l
  · rw [ite_eq_right (by omega)]
    have hrec := arcsinAntiderivSCoeff_of_lt hkl
    have hden : (2 * (k : ℚ) - 1) ≠ 0 := by
      intro h
      have hZ : (2 * (k : ℤ) - 1 : ℤ) = 0 := by exact_mod_cast h
      omega
    have hmul : (2 * (k : ℚ) - 1) * arcsinAntiderivSCoeff l k =
        8 * ((k : ℚ) + 1) * arcsinAntiderivSCoeff l (k + 1) := by
      rw [hrec]; field_simp
    linarith
  · by_cases hkeq : k = l
    · subst k
      rw [ite_eq_left rfl]
      have hgt : arcsinAntiderivSCoeff l (l + 1) = 0 := by
        simp [arcsinAntiderivSCoeff]
      rw [hgt, arcsinAntiderivSCoeff_self l]
      have hden : (1 - 2 * (l : ℚ)) ≠ 0 := by
        intro h
        have hZ : (1 - 2 * (l : ℤ) : ℤ) = 0 := by exact_mod_cast h
        omega
      field_simp; ring
    · rw [ite_eq_right hkeq]
      have h1 : arcsinAntiderivSCoeff l k = 0 := by
        simp [arcsinAntiderivSCoeff, show l < k by omega]
      have h2 : arcsinAntiderivSCoeff l (k + 1) = 0 := by
        simp [arcsinAntiderivSCoeff, show l < k + 1 by omega]
      rw [h1, h2]; ring

private theorem hasDerivAt_arcsin_sqrt_div_two {x : ℝ} (hx0 : 0 < x) (hx4 : x < 4) :
    HasDerivAt (fun y : ℝ => Real.arcsin (√y / 2)) (1 / (2 * √x * √(4 - x))) x := by
  have hsq : HasDerivAt (fun y : ℝ => √y / 2) (1 / (4 * √x)) x := by
    have h := (Real.hasDerivAt_sqrt hx0.ne').div_const 2
    convert h using 1
    ring
  have h4eq : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt1 : √x / 2 < 1 := by
    have : √x < √4 := Real.sqrt_lt_sqrt hx0.le hx4
    linarith
  have hgt : -1 < √x / 2 := by
    have : 0 ≤ √x := Real.sqrt_nonneg x
    linarith
  have harc : HasDerivAt (fun y : ℝ => Real.arcsin (√y / 2))
      (1 / √(1 - (√x / 2) ^ 2) * (1 / (4 * √x))) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_arcsin (ne_of_gt hgt) (ne_of_lt hlt1)).comp x hsq
  convert harc using 1
  have h4x : 0 < 4 - x := by linarith
  have hsqrt_id : √(1 - (√x / 2) ^ 2) = √(4 - x) / 2 := by
    rw [div_pow, Real.sq_sqrt hx0.le]
    have h1 : (1 : ℝ) - x / 2 ^ 2 = (4 - x) / 4 := by ring
    rw [h1, Real.sqrt_div h4x.le, h4eq]
  rw [hsqrt_id]
  have hsx : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
  have hs4x : √(4 - x) ≠ 0 := (Real.sqrt_pos.mpr h4x).ne'
  field_simp
  norm_num

private theorem hasDerivAt_sqrt_four_sub {x : ℝ} (hx4 : x < 4) :
    HasDerivAt (fun y : ℝ => √(4 - y)) (-1 / (2 * √(4 - x))) x := by
  have hsub : HasDerivAt (fun y : ℝ => (4 : ℝ) - y) (-1) x := (hasDerivAt_id x).const_sub 4
  have h := hsub.sqrt (show (4 : ℝ) - x ≠ 0 by linarith)
  convert h using 1

private theorem hasDerivAt_aeval_rat (p : ℚ[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => aeval y p) (aeval x (derivative p)) x := by
  have h := (p.map (algebraMap ℚ ℝ)).hasDerivAt x
  have hfun : (fun y : ℝ => (p.map (algebraMap ℚ ℝ)).eval y) = (fun y : ℝ => aeval y p) := by
    ext y; rw [aeval_def, eval₂_eq_eval_map]
  rw [hfun, derivative_map] at h
  rwa [aeval_def, eval₂_eq_eval_map]

/-- **Antiderivative of $x^l H(x)$.** Let $l \ge 1$, let $Q_l$ and $C_l$ be Zurita's polynomial and
constant, and let $H$ be the closed form of the reciprocal central binomial series. Then there
is a polynomial $P$ with rational coefficients such that $P(0) = 0$ and
$2(4 - x) P'(x) = 8x^l - Q_l(x)$ as polynomials. Moreover, for every such $P$ and every real
number $x$ with $0 < x < 4$, the real function
$$
F(y) = P(y) + C_l \arcsin(\sqrt{y}/2)^2 +
\frac{\arcsin(\sqrt{y}/2)\,\sqrt{y}}{\sqrt{4 - y}}\, Q_l(y)
$$
has derivative $x^l H(x)$ at $x$.

Such a $P$ is unique: it is the paper's polynomial $P_l$ (Definition 2), and $F$ is an
antiderivative of $x^l H(x)$ on $0 < x < 4$.

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Lemma 5 (`jis-2024-24.6.8-lem-5`). -/
public theorem hasDerivAt_arcsinAntiderivP_pow_mul_centralBinomReciprocalH {l : ℕ}
    (hl : 1 ≤ l) :
    (∃ P : ℚ[X], P.eval 0 = 0 ∧
      2 * (C 4 - X) * derivative P = 8 * X ^ l - arcsinAntiderivQ l) ∧
    ∀ P : ℚ[X], P.eval 0 = 0 → 2 * (C 4 - X) * derivative P = 8 * X ^ l - arcsinAntiderivQ l →
      ∀ x : ℝ, 0 < x → x < 4 →
        HasDerivAt (fun y : ℝ => aeval y P + (arcsinAntiderivC l : ℝ) * Real.arcsin (√y / 2) ^ 2 +
            Real.arcsin (√y / 2) * √y / √(4 - y) * aeval y (arcsinAntiderivQ l))
          (x ^ l * centralBinomReciprocalH x) x := by
  have hQode := arcsinAntiderivQ_ode hl
  constructor
  · have heval4 : (8 * X ^ l - arcsinAntiderivQ l).eval 4 = 0 := by
      have h4 := congrArg (eval (4 : ℚ)) hQode
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_pow] at h4
      have hQ4 : (arcsinAntiderivQ l).eval 4 = 8 * 4 ^ l := by
        have hpow : (4 : ℚ) ^ (l + 1) = 4 * 4 ^ l := by ring
        linarith
      simp [hQ4]
    have hdvd : (X - C 4) ∣ (8 * X ^ l - arcsinAntiderivQ l) :=
      dvd_iff_isRoot.mpr heval4
    obtain ⟨R, hR⟩ := hdvd
    let S : ℚ[X] := C (-1 / 2 : ℚ) * R
    have hS : 2 * (C 4 - X) * S = 8 * X ^ l - arcsinAntiderivQ l := by
      have h2half : (2 : ℚ[X]) * C (-1 / 2 : ℚ) = -1 := by
        rw [show (2 : ℚ[X]) = C 2 from rfl, ← map_mul]; norm_num
      dsimp only [S]
      rw [hR]
      calc 2 * (C 4 - X) * (C (-1 / 2) * R)
          = (2 * C (-1 / 2)) * (C 4 - X) * R := by ring
        _ = (-1) * (C 4 - X) * R := by rw [h2half]
        _ = (X - C 4) * R := by ring
    let P : ℚ[X] := ∑ k ∈ Finset.range (S.natDegree + 1),
      C (S.coeff k / ((k : ℚ) + 1)) * X ^ (k + 1)
    refine ⟨P, ?_, ?_⟩
    · change (evalRingHom 0) P = 0
      dsimp only [P]
      rw [map_sum]
      simp [coe_evalRingHom]
    · have hderivP : derivative P = S := by
        ext k
        change (lcoeff ℚ k) (derivative P) = S.coeff k
        dsimp only [P]
        rw [map_sum, map_sum]
        have hterm (b : ℕ) : (lcoeff ℚ k)
            (derivative (C (S.coeff b / ((b : ℚ) + 1)) * X ^ (b + 1))) =
            if k = b then S.coeff b else 0 := by
          rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow]
          simp only [Nat.add_sub_cancel]
          have hne : ((b : ℚ) + 1) ≠ 0 := by positivity
          have h1 : C (S.coeff b / ((b : ℚ) + 1)) * (C ((b + 1 : ℕ) : ℚ) * X ^ b) =
              C (S.coeff b) * X ^ b := by
            rw [← mul_assoc, ← map_mul, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hne]
          rw [h1, lcoeff_apply, coeff_C_mul_X_pow]
        simp only [hterm]
        by_cases hk : k ≤ S.natDegree
        · rw [Finset.sum_eq_single k]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
        · rw [Finset.sum_eq_zero]
          · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro b hb; have : b < S.natDegree + 1 := Finset.mem_range.mp hb
            simp [show k ≠ b by omega]
      rw [hderivP, hS]
  · intro P _ hP x hx0 hx4
    have h4x : 0 < 4 - x := by linarith
    have hsx : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hs4x : √(4 - x) ≠ 0 := (Real.sqrt_pos.mpr h4x).ne'
    have hP_d := hasDerivAt_aeval_rat P x
    have hQ_d := hasDerivAt_aeval_rat (arcsinAntiderivQ l) x
    have harc := hasDerivAt_arcsin_sqrt_div_two hx0 hx4
    have hsqx : HasDerivAt (fun y : ℝ => √y) (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx0.ne'
    have hsq4 := hasDerivAt_sqrt_four_sub hx4
    have hterm2 : HasDerivAt (fun y : ℝ => (arcsinAntiderivC l : ℝ) * Real.arcsin (√y / 2) ^ 2)
        ((arcsinAntiderivC l : ℝ) * (2 * Real.arcsin (√x / 2) ^ (2 - 1) *
          (1 / (2 * √x * √(4 - x))))) x :=
      (harc.pow 2).const_mul _
    have hterm3 : HasDerivAt (fun y : ℝ => Real.arcsin (√y / 2) * √y / √(4 - y) *
          aeval y (arcsinAntiderivQ l))
        (((1 / (2 * √x * √(4 - x)) * √x + Real.arcsin (√x / 2) * (1 / (2 * √x))) * √(4 - x) -
            Real.arcsin (√x / 2) * √x * (-1 / (2 * √(4 - x)))) / √(4 - x) ^ 2 *
            aeval x (arcsinAntiderivQ l) +
          Real.arcsin (√x / 2) * √x / √(4 - x) * aeval x (derivative (arcsinAntiderivQ l))) x :=
      ((harc.mul hsqx).div hsq4 hs4x).mul hQ_d
    have htot := (hP_d.add hterm2).add hterm3
    convert htot using 1
    have hP_ev : 2 * (4 - x) * aeval x (derivative P) =
        8 * x ^ l - aeval x (arcsinAntiderivQ l) := by
      have h := congrArg (aeval x) hP
      simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_C, aeval_X,
        eq_ratCast, Rat.cast_ofNat] using h
    have hQ_ev : (arcsinAntiderivC l : ℝ) * (4 - x) + 2 * aeval x (arcsinAntiderivQ l) +
        x * (4 - x) * aeval x (derivative (arcsinAntiderivQ l)) = 4 * x ^ (l + 1) := by
      have h := congrArg (aeval x) hQode
      simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_C, aeval_X,
        eq_ratCast, Rat.cast_ofNat] using h
    have hsqx2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
    have hsq42 : √(4 - x) ^ 2 = 4 - x := Real.sq_sqrt h4x.le
    have hsq43 : √(4 - x) ^ 3 = (4 - x) * √(4 - x) := by rw [pow_succ, hsq42]
    have h4x_ne : (4 : ℝ) - x ≠ 0 := h4x.ne'
    have hP_ev' : aeval x (derivative P) =
        (8 * x ^ l - aeval x (arcsinAntiderivQ l)) / (2 * (4 - x)) := by
      field_simp; linarith
    have hQ_ev' : aeval x (derivative (arcsinAntiderivQ l)) =
        (4 * x ^ l * x - (arcsinAntiderivC l : ℝ) * (4 - x) -
          2 * aeval x (arcsinAntiderivQ l)) / (x * (4 - x)) := by
      have hne : x * (4 - x) ≠ 0 := mul_ne_zero hx0.ne' h4x_ne
      rw [pow_succ] at hQ_ev
      field_simp; linarith
    rw [hP_ev', hQ_ev']
    unfold centralBinomReciprocalH
    norm_num only [Nat.reduceSub, pow_one]
    field_simp
    simp only [hsq42]
    ring_nf
    simp only [hsqx2, hsq42]
    ring

/-- **Antiderivative of $x^{l - 1/2} H(x)$.** Let $l \ge 0$, let $S_l$ be Zurita's polynomial, and
let $H$ be the closed form of the reciprocal central binomial series. Then there is a polynomial
$T$ with rational coefficients such that $(4 - x)(2x T'(x) + T(x)) = 8x^l - S_l(x)$ as
polynomials. Moreover, for every such $T$ and every real number $x$ with $0 < x < 4$, the real
function
$$
G(y) = T(y)\sqrt{y} + \frac{\arcsin(\sqrt{y}/2)}{\sqrt{4 - y}}\, S_l(y)
$$
has derivative $\frac{x^l}{\sqrt{x}} H(x)$ at $x$.

Such a $T$ is unique: it is the paper's polynomial $T_{l-1}$ (Definition 4, with $T_{-1} = 0$).

Source: Rimer Zurita, *Elementary Functions Associated with Series Involving Reciprocals of
Central Binomial Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.6.8,
Lemma 6 (`jis-2024-24.6.8-lem-6`). -/
public theorem hasDerivAt_arcsinAntiderivT_pow_mul_centralBinomReciprocalH (l : ℕ) :
    (∃ T : ℚ[X], (C 4 - X) * (2 * X * derivative T + T) = 8 * X ^ l - arcsinAntiderivS l) ∧
    ∀ T : ℚ[X], (C 4 - X) * (2 * X * derivative T + T) = 8 * X ^ l - arcsinAntiderivS l →
      ∀ x : ℝ, 0 < x → x < 4 →
        HasDerivAt (fun y : ℝ => aeval y T * √y +
            Real.arcsin (√y / 2) / √(4 - y) * aeval y (arcsinAntiderivS l))
          (x ^ l / √x * centralBinomReciprocalH x) x := by
  have hSode := arcsinAntiderivS_ode l
  constructor
  · have heval4 : (8 * X ^ l - arcsinAntiderivS l).eval 4 = 0 := by
      have h4 := congrArg (eval (4 : ℚ)) hSode
      simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_ofNat, eval_pow] at h4
      have hS4 : (arcsinAntiderivS l).eval 4 = 8 * 4 ^ l := by linarith
      simp [hS4]
    have hdvd : (X - C 4) ∣ (8 * X ^ l - arcsinAntiderivS l) :=
      dvd_iff_isRoot.mpr heval4
    obtain ⟨R, hR⟩ := hdvd
    let U : ℚ[X] := -R
    have hU : (C 4 - X) * U = 8 * X ^ l - arcsinAntiderivS l := by
      dsimp only [U]; rw [hR]; ring
    let T : ℚ[X] := ∑ k ∈ Finset.range (U.natDegree + 1),
      C (U.coeff k / (2 * (k : ℚ) + 1)) * X ^ k
    refine ⟨T, ?_⟩
    have hT_coeff (k : ℕ) : T.coeff k = U.coeff k / (2 * (k : ℚ) + 1) := by
      change (lcoeff ℚ k) T = _
      dsimp only [T]
      rw [map_sum]
      simp only [lcoeff_apply, coeff_C_mul_X_pow]
      by_cases hk : k ≤ U.natDegree
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_eq_zero]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
        · intro b hb; have : b < U.natDegree + 1 := Finset.mem_range.mp hb
          simp [show k ≠ b by omega]
    have hTU : 2 * X * derivative T + T = U := by
      ext k
      have hX1 : (X * derivative T).coeff k = (k : ℚ) * T.coeff k := by
        cases k with
        | zero => simp
        | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      rw [coeff_add, mul_assoc, coeff_ofNat_mul, hX1, hT_coeff]
      have hne : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hTU, hU]
  · intro T hT x hx0 hx4
    have h4x : 0 < 4 - x := by linarith
    have hsx : √x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
    have hs4x : √(4 - x) ≠ 0 := (Real.sqrt_pos.mpr h4x).ne'
    have hT_d := hasDerivAt_aeval_rat T x
    have hS_d := hasDerivAt_aeval_rat (arcsinAntiderivS l) x
    have harc := hasDerivAt_arcsin_sqrt_div_two hx0 hx4
    have hsqx : HasDerivAt (fun y : ℝ => √y) (1 / (2 * √x)) x := Real.hasDerivAt_sqrt hx0.ne'
    have hsq4 := hasDerivAt_sqrt_four_sub hx4
    have hterm1 := hT_d.mul hsqx
    have hterm2 := (harc.div hsq4 hs4x).mul hS_d
    have htot := hterm1.add hterm2
    convert htot using 1
    dsimp only [Pi.div_apply]
    have hT_ev : (4 - x) * (2 * x * aeval x (derivative T) + aeval x T) =
        8 * x ^ l - aeval x (arcsinAntiderivS l) := by
      have h := congrArg (aeval x) hT
      simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_C, aeval_X,
        eq_ratCast, Rat.cast_ofNat] using h
    have hS_ev : aeval x (arcsinAntiderivS l) +
        2 * (4 - x) * aeval x (derivative (arcsinAntiderivS l)) = 8 * x ^ l := by
      have h := congrArg (aeval x) hSode
      simpa only [map_mul, map_sub, map_add, map_pow, map_ofNat, aeval_C, aeval_X,
        eq_ratCast, Rat.cast_ofNat] using h
    have hsqx2 : √x ^ 2 = x := Real.sq_sqrt hx0.le
    have hsq42 : √(4 - x) ^ 2 = 4 - x := Real.sq_sqrt h4x.le
    have hsq43 : √(4 - x) ^ 3 = (4 - x) * √(4 - x) := by rw [pow_succ, hsq42]
    have h4x_ne : (4 : ℝ) - x ≠ 0 := h4x.ne'
    have hT_ev' : aeval x (derivative T) =
        (8 * x ^ l - aeval x (arcsinAntiderivS l) - (4 - x) * aeval x T) / (2 * x * (4 - x)) := by
      have hne : 2 * x * (4 - x) ≠ 0 := by positivity
      field_simp; linarith
    have hS_ev' : aeval x (derivative (arcsinAntiderivS l)) =
        (8 * x ^ l - aeval x (arcsinAntiderivS l)) / (2 * (4 - x)) := by
      field_simp; linarith
    rw [hT_ev', hS_ev']
    unfold centralBinomReciprocalH
    field_simp
    rw [hsqx2, hsq43, hsq42]
    ring

end

end MetaMathlibExt
