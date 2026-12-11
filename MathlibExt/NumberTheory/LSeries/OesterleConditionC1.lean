/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.NumberTheory.ModularForms.RamanujanExponent
public import MathlibExt.NumberTheory.LSeries.QuadraticZetaQuotientCoefficients

/-!
# Goldfeld's condition (C1) for the series of a weight-two newform

* `MetaMathlibExt.norm_coeff_le_zeta_two_mul_sub_one_sq`: for `c`, `c'` completely multiplicative
  with `|c(p)|, |c'(p)| ≤ 1`, `∏_p ((1 - c(p) p^{1-2s})(1 - c'(p) p^{1-2s}))^{-1} ≪ ζ(2s - 1)²`;
  `MetaMathlibExt.norm_coeff_le_zeta_two_mul_sub_one_sq_of_isSatakePair` is the case
  `c(p) = α_p²`, `c'(p) = β_p²` for Satake parameters of absolute value `1`;
* `MetaMathlibExt.norm_coeff_le_dedekindZeta_div_zeta_sq`: for a fundamental discriminant `D`
  with Kronecker symbol `χ_D = (D/·)` and `γ`, `η` completely multiplicative with
  `|γ(p)|, |η(p)| ≤ 1`,
  `∏_p (1 + γ(p) u)(1 + η(p) u)/((1 - χ_D(p)γ(p) u)(1 - χ_D(p)η(p) u)) ≪ (∑_n √n ν_D(n) n^{-s})²`,
  `u = p^{1/2-s}`, `ν_D = |μ| ⋆ χ_D`; for a fundamental discriminant `D ≠ 1` and `K = ℚ(√D)`,
  `ζ_K(s) = ζ(s) L(s, χ_D)` makes `∑_n √n ν_D(n) n^{-s}` the series `ζ_K(s - 1/2)/ζ(2s - 1)`
  (Oesterlé §1.1 and (1.3.2), stated there for imaginary `K`), an identification not proved here;

where `A ≪ B` means that each coefficient of `A` is at most the corresponding coefficient of `B` in
absolute value; the products are written for the Dirichlet series whose coefficients the
declarations bound, and their Euler products are not proved here. These are the coefficient
bounds behind the two halves of condition (C1) of Oesterlé's form of Goldfeld's criterion for
`Ψ = L(f, s) L(f ⊗ λ, s)` and `G = L(f ⊗ χ, s)/L(f ⊗ λ, s)`; those identifications are not proved
here either.

Both series are Dirichlet convolutions of series whose coefficients are bounded termwise: for `Ψ`
by `|c(m)| ≤ 1`, and for `G` by `|γ(n)| ≤ 1` after grouping `|μ| γ √· ⋆ χ_D γ √·` into
`γ √· ν_D`, where
`ν_D = |μ| ⋆ χ_D ≥ 0`.
-/

@[expose] public section

namespace MetaMathlibExt

open MathlibExt.NumberTheory.RamanujanExponent
open scoped LSeries.notation

/-- The coefficients of the Dirichlet series `∑_m c(m) m (m²)^{-s}`: `sqCoeff c n` is `m c(m)` when
`n = m²` is a square, and `0` when `n` is not a square. -/
noncomputable def sqCoeff (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  if IsSquare n then (Nat.sqrt n : ℂ) * c (Nat.sqrt n) else 0

/-- The coefficients of the Dirichlet series `∑_m m (m²)^{-s}`, which is `ζ(2s - 1)` for
`Re s > 1`: `sqWeight n` is `m` when `n = m²` is a square, and `0` when `n` is not a square. -/
noncomputable def sqWeight (n : ℕ) : ℝ :=
  if IsSquare n then (Nat.sqrt n : ℝ) else 0

-- A completely multiplicative function with values of norm at most `1` at the primes has values
-- of norm at most `1` at every positive integer.
private theorem norm_le_one_of_norm_prime_le_one (c : ℕ →*₀ ℂ) (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1)
    {m : ℕ}
    (hm : m ≠ 0) : ‖c m‖ ≤ 1 := by
  induction m using Nat.recOnMul with
  | zero => exact absurd rfl hm
  | one => simp
  | prime p hp => exact hc p hp
  | mul a b iha ihb =>
    have ha : a ≠ 0 := left_ne_zero_of_mul hm
    have hb : b ≠ 0 := right_ne_zero_of_mul hm
    rw [map_mul, norm_mul]
    exact (mul_le_mul (iha ha) (ihb hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

-- When `|c(p)| ≤ 1` at every prime `p`, the coefficients of `∑_m c(m) m (m²)^{-s}` are bounded
-- by those of `ζ(2s - 1)`.
private theorem norm_sqCoeff_le (c : ℕ →*₀ ℂ) (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) (n : ℕ) :
    ‖sqCoeff c n‖ ≤ sqWeight n := by
  unfold sqCoeff sqWeight
  split_ifs with h
  · rcases eq_or_ne (Nat.sqrt n) 0 with h0 | h0
    · simp [h0]
    · rw [norm_mul, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_le_one_of_norm_prime_le_one c hc h0)
        (Nat.cast_nonneg _)).trans_eq (mul_one _)
  · simp

-- Coefficientwise bounds pass to Dirichlet convolutions.
private theorem norm_convolution_le {f g : ℕ → ℂ} {F G : ℕ → ℝ} (hf : ∀ n, ‖f n‖ ≤ F n)
    (hg : ∀ n, ‖g n‖ ≤ G n) (n : ℕ) : ‖(f ⍟ g) n‖ ≤ (F ⍟ G) n := by
  rw [LSeries.convolution_def, LSeries.convolution_def]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) ((norm_nonneg _).trans (hf _))

/--
**Coefficient bound $\Psi(s) \ll \zeta(2s - 1)^2$ for bounded completely multiplicative $c$, $c'$.**
Let $c$, $c'$ be completely multiplicative with $|c(p)| \le 1$ and $|c'(p)| \le 1$ at every prime
$p$. Then the Dirichlet series
$$\Psi(s) = \Bigl(\sum_m c(m)\, m \cdot m^{-2s}\Bigr)\Bigl(\sum_m c'(m)\, m \cdot m^{-2s}\Bigr)$$
is dominated, coefficient by coefficient, by
$\zeta(2s - 1)^2 = \bigl(\sum_m m \cdot m^{-2s}\bigr)^2$: for every $n$, the absolute value of the
$n$-th coefficient of $\Psi$ is at most the $n$-th coefficient of $\zeta(2s - 1)^2$.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2 (states
that (C1), including $\Psi(s) \ll \zeta(2s - 1)^2$, holds for
$\Psi(s) = L(f, s) L(f \otimes \lambda, s)$, with $f$ a normalized newform of weight $2$ and
$\lambda(p) = -1$ at every prime, under its hypothesis on the order of the zero of $L(f, s)$ at
$s = 1$; it does not state the bound for arbitrary completely multiplicative $c$, $c'$ with
$|c(p)|, |c'(p)| \le 1$). -/
theorem norm_coeff_le_zeta_two_mul_sub_one_sq (c c' : ℕ →*₀ ℂ)
    (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) (hc' : ∀ p, p.Prime → ‖c' p‖ ≤ 1) (n : ℕ) :
    ‖(sqCoeff c ⍟ sqCoeff c') n‖ ≤ (sqWeight ⍟ sqWeight) n :=
  norm_convolution_le (norm_sqCoeff_le c hc) (norm_sqCoeff_le c' hc') n

/-- **Coefficient bound $\Psi(s) \ll \zeta(2s - 1)^2$ for Satake pairs of local exponent $0$.**
For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$
write $A \ll B$ if $|a_n| \le b_n$ for every $n \ge 1$. For each prime $p$ let $\alpha_p, \beta_p$
be complex numbers forming a Satake pair with local exponent $0$ at $p$ (`IsSatakePair p 0`), that
is $|\alpha_p \beta_p| = 1$ and $|\alpha_p| = |\beta_p| = 1$, and let $c$, $c'$ be completely
multiplicative functions on the natural numbers ($c(0) = 0$, $c(1) = 1$ and $c(mn) = c(m) c(n)$
for all $m, n$, and likewise for $c'$) with $c(p) = \alpha_p^2$ and $c'(p) = \beta_p^2$ at every
prime $p$. Let
$$\Psi(s) = \Bigl(\sum_{m \ge 1} c(m)\, m \cdot m^{-2s}\Bigr)
  \Bigl(\sum_{m \ge 1} c'(m)\, m \cdot m^{-2s}\Bigr).$$
Then $\Psi(s) \ll \zeta(2s - 1)^2 = \bigl(\sum_{m \ge 1} m \cdot m^{-2s}\bigr)^2$.

The series are compared through their coefficients, with no convergence assumed: the coefficient
of $\sum_m c(m)\, m \cdot m^{-2s}$ at $k$ is $c(m)\, m$ if $k = m^2$ and $0$ otherwise
(`sqCoeff c`), that of $\zeta(2s - 1)$ is $m$ if $k = m^2$ and $0$ otherwise (`sqWeight`), and
the coefficient at $n$ of a product of two Dirichlet series is the Dirichlet convolution
$\sum_{kl = n} a_k b_l$ of their coefficients. The inequality is stated for every
$n \in \mathbb{N}$.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2.
Proposition 2 states that conditions (C1) to (C4) of §3, (C1) including
$\Psi(s) \ll \zeta(2s - 1)^2$, hold for $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$, with $f$ a
normalized newform of weight $2$ and $\lambda$ the multiplicative function with $\lambda(p) = -1$
at every prime $p$ (§1.4), under its hypothesis on the order of the zero of $L(f, s)$ at $s = 1$,
and says that they follow from the properties of modular forms recalled in its §2. The source does
not state the bound for an arbitrary family of Satake pairs of local exponent $0$. -/
theorem norm_coeff_le_zeta_two_mul_sub_one_sq_of_isSatakePair {α β : ℕ → ℂ}
    (hαβ : ∀ p : ℕ, p.Prime → IsSatakePair (p : ℝ) 0 (α p) (β p)) (c c' : ℕ →*₀ ℂ)
    (hc : ∀ p, p.Prime → c p = α p ^ 2) (hc' : ∀ p, p.Prime → c' p = β p ^ 2) (n : ℕ) :
    ‖(sqCoeff c ⍟ sqCoeff c') n‖ ≤ (sqWeight ⍟ sqWeight) n :=
  norm_coeff_le_zeta_two_mul_sub_one_sq c c'
    (fun p hp => (show ‖c p‖ = 1 by
      rw [hc p hp, norm_pow, (hαβ p hp).2.1, Real.rpow_zero, one_pow]).le)
    (fun p hp => (show ‖c' p‖ = 1 by
      rw [hc' p hp, norm_pow, (hαβ p hp).2.2, neg_zero, Real.rpow_zero, one_pow]).le) n

/-- The Dirichlet convolution of `n ↦ |μ(n)| γ(n) √n` and `n ↦ χ_D(n) γ(n) √n`, where
`χ_D(n) = (D/n)` is the Kronecker symbol, for any integer `D` and any `γ : ℕ →*₀ ℂ`: the
coefficients of the product of the Dirichlet series `∑_n |μ(n)| γ(n) √n n^{-s}` and
`∑_n χ_D(n) γ(n) √n n^{-s}`. Formally this product is the Euler product
`∏_p (1 + γ(p) p^{1/2-s}) / (1 - χ_D(p) γ(p) p^{1/2-s})`, which is not proved here. -/
noncomputable def twistedFactorCoeff (D : ℤ) (γ : ℕ →*₀ ℂ) : ℕ → ℂ :=
  (fun n => ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * γ n * (Real.sqrt n : ℂ)) ⍟
    (fun n => (kroneckerSym D n : ℂ) * γ n * (Real.sqrt n : ℂ))

/-- The coefficients `√n ν_D(n)` of the Dirichlet series `∑_n √n ν_D(n) n^{-s}`, where
`ν_D = |μ| ⋆ χ_D` (`MetaMathlibExt.AbsMoebiusKronecker.nu`) and `χ_D(n) = (D/n)` is the Kronecker
symbol, for any integer `D`. For a fundamental discriminant `D ≠ 1` and `K = ℚ(√D)` this series is
`ζ_K(s - 1/2)/ζ(2s - 1)` (Oesterlé §1.1 and (1.3.2), stated there for imaginary `K`), an
identification not proved here. -/
noncomputable def dedekindZetaQuotientCoeff (D : ℤ) (n : ℕ) : ℝ :=
  Real.sqrt n * (AbsMoebiusKronecker.nu D n : ℝ)

-- As `γ(n) √n` is completely multiplicative, the coefficients are `γ(n) √n ν_D(n)`.
private theorem twistedFactorCoeff_eq (D : ℤ) (γ : ℕ →*₀ ℂ) (n : ℕ) :
    twistedFactorCoeff D γ n = γ n * (Real.sqrt n : ℂ) * (AbsMoebiusKronecker.nu D n : ℂ) := by
  rw [twistedFactorCoeff, LSeries.convolution_def, AbsMoebiusKronecker.nu_apply]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.1 hx
  rw [← hx'.1, map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  ring

-- For a fundamental discriminant `D` and `|γ(p)| ≤ 1` at every prime `p`,
-- `|γ(n) √n ν_D(n)| ≤ √n ν_D(n)`, as `|γ(n)| ≤ 1` and `ν_D ≥ 0`.
private theorem norm_twistedFactorCoeff_le {D : ℤ} (hD : IsFundamentalDiscriminant D) (γ : ℕ →*₀ ℂ)
    (hγ : ∀ p, p.Prime → ‖γ p‖ ≤ 1) (n : ℕ) :
    ‖twistedFactorCoeff D γ n‖ ≤ dedekindZetaQuotientCoeff D n := by
  rw [twistedFactorCoeff_eq, dedekindZetaQuotientCoeff]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnu := AbsMoebiusKronecker.nu_nonneg hD.ne_neg_one n
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_intCast, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), abs_of_nonneg (by exact_mod_cast hnu)]
  have := norm_le_one_of_norm_prime_le_one γ hγ hn
  have h0 : 0 ≤ Real.sqrt n * (AbsMoebiusKronecker.nu D n : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hnu)
  nlinarith [norm_nonneg (γ n)]

/-- **Coefficientwise bound for `L(f ⊗ χ, s) / L(f ⊗ λ, s)`.** Let `D` be a fundamental
discriminant with Kronecker symbol `χ(n) = (D/n)`, and let `γ`, `η` be completely multiplicative
with `|γ(p)| ≤ 1` and `|η(p)| ≤ 1` at every prime `p`. Then the Dirichlet series `G(s)`, the
product of `∑_n |μ(n)| γ(n) √n n^{-s}`, `∑_n χ(n) γ(n) √n n^{-s}` and the same two series for `η`
(`twistedFactorCoeff`), formally the Euler product
$$\prod_p \frac{(1 + \gamma(p) p^{1/2-s})(1 + \eta(p) p^{1/2-s})}
  {(1 - \chi(p)\gamma(p) p^{1/2-s})(1 - \chi(p)\eta(p) p^{1/2-s})},$$
is dominated, coefficient by coefficient, by the square of `∑_n √n ν_D(n) n^{-s}`
(`dedekindZetaQuotientCoeff`), `ν_D = |μ| ⋆ χ` (`MetaMathlibExt.AbsMoebiusKronecker.nu`).

For a normalized newform `f` of weight two with trivial nebentypus and level prime to `D`,
Oesterlé applies this with `G = L(f ⊗ χ, s) / L(f ⊗ λ, s)`: the second half of condition (C1) of
his form of Goldfeld's criterion. For `D ≠ 1` and `K = ℚ(√D)`, `ζ_K(s) = ζ(s) L(s, χ)` makes
`∑_n √n ν_D(n) n^{-s}` the series `ζ_K(s - 1/2)/ζ(2s - 1)` (Oesterlé §1.1 and (1.3.2), stated
there for imaginary `K`); this declaration does not prove that identification, the Euler product
of `G`, or its identification with `L(f ⊗ χ, s)/L(f ⊗ λ, s)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2. -/
theorem norm_coeff_le_dedekindZeta_div_zeta_sq {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (γ η : ℕ →*₀ ℂ) (hγ : ∀ p, p.Prime → ‖γ p‖ ≤ 1) (hη : ∀ p, p.Prime → ‖η p‖ ≤ 1) (n : ℕ) :
    ‖(twistedFactorCoeff D γ ⍟ twistedFactorCoeff D η) n‖ ≤
      (dedekindZetaQuotientCoeff D ⍟ dedekindZetaQuotientCoeff D) n :=
  norm_convolution_le (norm_twistedFactorCoeff_le hD γ hγ) (norm_twistedFactorCoeff_le hD η hη) n

end MetaMathlibExt
