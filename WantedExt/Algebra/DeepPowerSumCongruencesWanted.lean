/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Algebra.DeepPowerSumCongruences
public import MathlibExt.Algebra.DeepPowerSumCongruences.ArtinHasse
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DividedPowerSpan
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdeal
public import MathlibExt.Algebra.DeepPowerSumCongruences.DVRMaximalIdealPow
public import MathlibExt.Algebra.DeepPowerSumCongruences.Moebius
public import MathlibExt.Algebra.DeepPowerSumCongruences.PadicInt
public import MathlibExt.Algebra.DeepPowerSumCongruences.Newton
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass
public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClassDisjointProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PartitionProduct
public import MathlibExt.Algebra.DeepPowerSumCongruences.PowerSumExp

/-!
# Elementary symmetric functions and deep power-sum congruences

Statements from Samuele Anni, Alexandru Ghitza and Anna Medvedovsky, *Elementary Symmetric
Functions and Deep Power-Sum Congruences*, INTEGERS 24 (2024), Article A46 (arXiv `2207.07108`,
TeX source read).

Conventions. A torsion-free `ℤ_(p)`-algebra `A` is a commutative ring with `IsAddTorsionFree A` in
which every natural number prime to `p` is a unit. An ideal `𝔞` is a *divided-power ideal* when
`a ^ k / k! ∈ 𝔞` for every `a ∈ 𝔞` and `k ≥ 1`; stated division-free as `IsDividedPowerIdeal`.
"`x ≡ y mod n𝔞`" is `∃ c ∈ 𝔞, x - y = n * c`. For a monic `P ∈ A[X]`, `polyElemSymm P n` is the
paper's `e_n(P)` and `polyPowerSum P n` its `p_n(P)`, defined through Newton's identities with
`p_0(P) = deg P`, as in the paper's Notation of Section 3.2. Symmetric functions are taken in
finitely many variables (`MvPolynomial σ ℚ`, `σ` finite), which loses nothing for identities
between them.

Proposition 3, `pow_mem_prime_pow_padicValNat_factorial_iff`, Kummer's theorem for multinomial
coefficients, `padicValNat_multinomial_eq_sum_carries`, and Corollary 24,
`padicValNat_sum_le_add_padicValNat_multinomial`, are proved in
`MathlibExt.Algebra.DeepPowerSumCongruences`.

The $p$-splitting relation `IsPSplitting`, the $p$-equivalence classes `pEquivClass` and their class
sums `pEquivClassSum` used below are defined in
`MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass`, which also proves that the signs in a
class sum are constant for odd $p$ (`pEquivClassSum_eq_neg_one_pow_smul`).
-/

open Polynomial

namespace MetaMathlibExt

@[expose] public section

/-- **The zero ideal is a divided-power ideal.** In every commutative ring, the zero ideal is a
divided-power ideal.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the definition). -/
theorem isDividedPowerIdeal_bot {A : Type*} [CommRing A] : IsDividedPowerIdeal (⊥ : Ideal A) := by
  intro a ha k hk
  rw [Ideal.mem_bot] at ha
  refine ⟨0, Ideal.zero_mem _, ?_⟩
  rw [ha, zero_pow (by omega), mul_zero]

/-- **Ideals with divided powers are divided-power ideals.** Let $I$ be an ideal of a commutative
ring $A$. If $I$ carries a divided-power structure $(\gamma_k)_{k \ge 0}$ in the usual sense, then
$I$ is a divided-power ideal: for every $a \in I$ and every $k \ge 1$ there is $c \in I$ with
$a^k = k!\, c$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Section 2.2 (the maps `γ_k(a) = a ^ k / k!`). -/
theorem DividedPowers.isDividedPowerIdeal {A : Type*} [CommRing A] {I : Ideal A}
    (hI : DividedPowers I) : IsDividedPowerIdeal I := by
  intro a ha k hk
  exact ⟨hI.dpow k a, hI.dpow_mem (by omega) ha, (hI.factorial_mul_dpow_eq_pow ha).symm⟩

/-- **Power-sum congruences imply elementary symmetric congruences.** Let $p$ be a prime and $A$ a
torsion-free commutative ring in which every natural number not divisible by $p$ is a unit (a
torsion-free $\mathbb{Z}_{(p)}$-algebra). Let $\mathfrak{a}$ be a divided-power ideal of $A$, let
$P, Q \in A[X]$ be monic and let $N$ be a natural number. Suppose that for every $n$ with
$1 \le n \le N$ there is $c \in \mathfrak{a}$ with $p_n(P) - p_n(Q) = n c$, that is,
$p_n(P) \equiv p_n(Q) \pmod{n \mathfrak{a}}$. Then $e_n(P) - e_n(Q) \in \mathfrak{a}$ for every $n$
with $1 \le n \le N$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 13 (`integers-2024-A46-prop-13`). -/
public theorem_wanted polyElemSymm_sub_mem_of_polyPowerSum_sub_mem {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommRing A] [IsAddTorsionFree A] (hA : ∀ n : ℕ, ¬ p ∣ n → IsUnit (n : A))
    {I : Ideal A} (hI : IsDividedPowerIdeal I) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    {N : ℕ}
    (h : ∀ n, 1 ≤ n → n ≤ N → ∃ c ∈ I, polyPowerSum P n - polyPowerSum Q n = (n : A) * c) :
    ∀ n, 1 ≤ n → n ≤ N → polyElemSymm P n - polyElemSymm Q n ∈ I

/-- **The Artin–Hasse exponential has $p$-integral coefficients.** Let $p$ be a prime and let
$F(z) = \exp\big(\sum_{j \ge 0} z^{p^j} / p^j\big) \in \mathbb{Q}[[z]]$ be the Artin–Hasse
exponential. For every $n \ge 0$, the coefficient of $z^n$ in $F$, written in lowest terms, has a
denominator not divisible by $p$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Corollary 29 (`integers-2024-A46-cor-29`). -/
public theorem_wanted artinHasse_coeff_den_not_dvd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ p ∣ (PowerSeries.coeff n (PowerSeries.subst
      (PowerSeries.mk fun m : ℕ => if p ^ Nat.log p m = m then (m : ℚ)⁻¹ else 0)
      (PowerSeries.exp ℚ) : PowerSeries ℚ)).den

/-- **$g_\lambda$ is $p$-integral.** Let $p$ be a prime, $\sigma$ a finite set of variables and
$\lambda$ a partition of $n$. Every coefficient of the $p$-equivalence class sum $g_\lambda$ in
$\mathbb{Q}[x_i : i \in \sigma]$ is a rational number whose denominator in lowest terms is not
divisible by $p$.

This is the paper's $g_\lambda \in \Lambda_{\mathbb{Z}_{(p)}}$, in finitely many variables.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Proposition 36 (`integers-2024-A46-prop-36`). -/
public theorem_wanted pEquivClassSum_coeff_den_not_dvd (σ : Type*) [Fintype σ] {p : ℕ}
    [Fact p.Prime] {n : ℕ} (l : n.Partition) (m : σ →₀ ℕ) :
    ¬ p ∣ ((pEquivClassSum σ p l.parts).coeff m).den

end

end MetaMathlibExt
