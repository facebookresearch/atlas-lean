/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.LSeries.Convolution
public import MathlibExt.NumberTheory.ModularForms.RamanujanExponent

/-!
# Oesterlé's coefficient bound `Ψ(s) ≪ ζ(2s - 1)²`

For Dirichlet series `A(s) = ∑ a_n n^{-s}` and `B(s) = ∑ b_n n^{-s}`, `A ≪ B` means `|a_n| ≤ b_n`
for every `n ≥ 1`.

* `MetaMathlibExt.OesterleNewformDomination.psi_coeff_bound`: if `(α_p, β_p)` is a Satake pair with
  local exponent `0` at every prime `p`, and `c`, `c'` are completely multiplicative with
  `c(p) = α_p²` and `c'(p) = β_p²`, then
  `(∑ c(m) m · m^{-2s}) (∑ c'(m) m · m^{-2s}) ≪ ζ(2s - 1)² = (∑ m · m^{-2s})²`.

The series are compared through their coefficients: the coefficient of `∑ c(m) m · m^{-2s}` at `k`
is `c(m) m` when `k = m²` and `0` otherwise, and the coefficients of a product of Dirichlet series
are the Dirichlet convolution `⍟` of theirs. No convergence is involved. Since `|c(m)| = 1` for
`m ≥ 1`, each coefficient of a factor has the absolute value of the matching coefficient of
`ζ(2s - 1)`, and the triangle inequality bounds the convolution.

Applying the bound to `Ψ(s) = L(f, s) L(f ⊗ λ, s)` for a normalized newform `f` of weight two needs,
as inputs not proved here, the Euler-product factorization of `L(f, s) L(f ⊗ λ, s)` and the
properties of the Satake parameters of `f`.
-/

@[expose] public section

open scoped LSeries.notation

namespace MetaMathlibExt.OesterleNewformDomination

open MathlibExt.NumberTheory.RamanujanExponent

-- Both members of a Satake pair with local exponent `0` have absolute value `1`.
private lemma norm_eq_one_of_isSatakePair {N : ℝ} {α β : ℂ} (h : IsSatakePair N 0 α β) :
    ‖α‖ = 1 ∧ ‖β‖ = 1 :=
  ⟨by rw [h.2.1, Real.rpow_zero], by rw [h.2.2, neg_zero, Real.rpow_zero]⟩

-- A function completely multiplicative on the positive integers, with `c 1 = 1` and `|c(p)| = 1`
-- at every prime `p`, has `|c(m)| = 1` for every `m ≥ 1`.
private lemma norm_eq_one_of_mul {c : ℕ → ℂ} (hc1 : c 1 = 1)
    (hc : ∀ m n, m ≠ 0 → n ≠ 0 → c (m * n) = c m * c n) (hcp : ∀ p : ℕ, p.Prime → ‖c p‖ = 1) :
    ∀ m, m ≠ 0 → ‖c m‖ = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => exact fun _ => by rw [hc1, norm_one]
  | prime p hp => exact fun _ => hcp p hp
  | mul a b ha hb =>
    intro hab
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [hc a b ha0 hb0, norm_mul, ha ha0, hb hb0, one_mul]

-- The coefficient of `∑ c(m) m · m^{-2s}` at `k` has the absolute value of that of `ζ(2s - 1)`.
private lemma norm_squareCoeff {c : ℕ → ℂ} (hc : ∀ m, m ≠ 0 → ‖c m‖ = 1) (k : ℕ) :
    ‖(if IsSquare k then c (Nat.sqrt k) * (Nat.sqrt k : ℂ) else 0)‖ =
      if IsSquare k then (Nat.sqrt k : ℝ) else 0 := by
  split_ifs
  · rcases eq_or_ne (Nat.sqrt k) 0 with h | h
    · simp [h]
    · rw [norm_mul, hc _ h, one_mul, Complex.norm_natCast]
  · simp

/-- **Oesterlé's coefficient bound $\Psi(s) \ll \zeta(2s - 1)^2$ for Satake pairs of local exponent
$0$.** For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and
$B(s) = \sum_{n \ge 1} b_n n^{-s}$ write $A \ll B$ if $|a_n| \le b_n$ for every $n \ge 1$. For each
prime $p$ let $\alpha_p, \beta_p$ be complex numbers forming a Satake pair with local exponent $0$
at $p$ (`IsSatakePair p 0`), that is
$|\alpha_p \beta_p| = 1$ and $|\alpha_p| = |\beta_p| = 1$, and let $c$, $c'$ be functions on the
natural numbers with $c(1) = c'(1) = 1$, completely multiplicative on the positive integers
($c(mn) = c(m) c(n)$ and $c'(mn) = c'(m) c'(n)$ for $m, n \ge 1$), with $c(p) = \alpha_p^2$ and
$c'(p) = \beta_p^2$ at every prime $p$. Let
$$\Psi(s) = \Bigl(\sum_{m \ge 1} c(m)\, m \cdot m^{-2s}\Bigr)
  \Bigl(\sum_{m \ge 1} c'(m)\, m \cdot m^{-2s}\Bigr).$$
Then $\Psi(s) \ll \zeta(2s - 1)^2 = \bigl(\sum_{m \ge 1} m \cdot m^{-2s}\bigr)^2$.

The series are compared through their coefficients, with no convergence assumed: the coefficient
of $\sum_m c(m)\, m \cdot m^{-2s}$ at $k$ is $c(m)\, m$ if $k = m^2$ and $0$ otherwise (that of
$\zeta(2s - 1)$ is $m$ if $k = m^2$ and $0$ otherwise), and the coefficient at $n$ of a product of
two Dirichlet series is the Dirichlet convolution $\sum_{kl = n} a_k b_l$ (`⍟`) of their
coefficients. The inequality is stated for every $n \in \mathbb{N}$.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C1) of §3 and §4.1, Proposition 2. The
source states $\Psi(s) \ll \zeta(2s - 1)^2$ for $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$, with
$f$ a normalized newform of weight $2$ and $\lambda$ completely multiplicative with
$\lambda(p) = -1$, and
says that it follows from the properties of newforms of its §2; the statement for an arbitrary
family of Satake pairs of local exponent $0$, and its proof, are derived here. -/
theorem psi_coeff_bound (α β c c' : ℕ → ℂ)
    (hαβ : ∀ p : ℕ, p.Prime → IsSatakePair (p : ℝ) 0 (α p) (β p))
    (hc1 : c 1 = 1) (hc : ∀ m n, m ≠ 0 → n ≠ 0 → c (m * n) = c m * c n)
    (hcp : ∀ p : ℕ, p.Prime → c p = α p ^ 2)
    (hc1' : c' 1 = 1) (hc' : ∀ m n, m ≠ 0 → n ≠ 0 → c' (m * n) = c' m * c' n)
    (hcp' : ∀ p : ℕ, p.Prime → c' p = β p ^ 2) (n : ℕ) :
    ‖((fun k : ℕ => if IsSquare k then c (Nat.sqrt k) * (Nat.sqrt k : ℂ) else 0) ⍟
        (fun k : ℕ => if IsSquare k then c' (Nat.sqrt k) * (Nat.sqrt k : ℂ) else 0)) n‖ ≤
      ((fun k : ℕ => if IsSquare k then (Nat.sqrt k : ℝ) else 0) ⍟
        (fun k : ℕ => if IsSquare k then (Nat.sqrt k : ℝ) else 0)) n := by
  have hcn : ∀ m, m ≠ 0 → ‖c m‖ = 1 := norm_eq_one_of_mul hc1 hc fun p hp => by
    rw [hcp p hp, norm_pow, (norm_eq_one_of_isSatakePair (hαβ p hp)).1, one_pow]
  have hcn' : ∀ m, m ≠ 0 → ‖c' m‖ = 1 := norm_eq_one_of_mul hc1' hc' fun p hp => by
    rw [hcp' p hp, norm_pow, (norm_eq_one_of_isSatakePair (hαβ p hp)).2, one_pow]
  simp only [LSeries.convolution_def]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [norm_mul, norm_squareCoeff hcn, norm_squareCoeff hcn']

end MetaMathlibExt.OesterleNewformDomination
