/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.NumberTheory.PrimeCounting.Chebyshev
import MathlibExt.NumberTheory.PrimeNumberTheorem

/-!
# The prime number theorem on shifted dyadic ranges

From the prime number theorem `π(n) ~ n / log n` this file derives its real-variable form
`π(⌊x⌋) ~ x / log x`, Chebyshev's form `ψ(x) ~ x`, the average `(∑_{n < M} Λ(n)) / M → 1`
over the natural numbers, and, for every fixed shift `h`, the limit
`(∑_{N ≤ n < 2N} Λ(n + h)) / N → 1`. The last statement is the main term `N / φ(q)` with
`q = 1` in the proof of Lemma 5.2 of J. Maynard, *Small gaps between primes*,
Ann. of Math. 181 (2015) 383–413.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace MathlibExt.NumberTheory.MaynardSieve

/-- **Prime number theorem, real-variable form.** Let $\pi(x)$ be the number of primes
$p \le x$. Then $\pi(\lfloor x \rfloor) \sim x / \log x$ as the real number $x$ tends to
$+\infty$.

Source: the prime number theorem (J. Hadamard, 1896; C. de la Vallée Poussin, 1896); the
passage from the integer to the real variable uses $\lfloor x \rfloor \sim x$ and
$\log \lfloor x \rfloor \sim \log x$. -/
theorem primeCounting_floor_isEquivalent :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x : ℝ => x / Real.log x := by
  have hfl : (fun x : ℝ => (⌊x⌋₊ : ℝ)) ~[atTop] fun x : ℝ => x :=
    isEquivalent_of_tendsto_one (by exact tendsto_nat_floor_div_atTop)
  have hlog : (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)) ~[atTop] fun x : ℝ => Real.log x :=
    hfl.log tendsto_id
  have hdiv : (fun x : ℝ => (⌊x⌋₊ : ℝ) / Real.log (⌊x⌋₊ : ℝ)) ~[atTop]
      fun x : ℝ => x / Real.log x := hfl.div hlog
  exact (PrimeNumberTheoremWanted.prime_number_theorem.comp_tendsto
    tendsto_nat_floor_atTop).trans hdiv

/-- **Prime number theorem, Chebyshev's form.** Let
$\psi(x) = \sum_{n \le x} \Lambda(n)$ be Chebyshev's function, where $\Lambda$ is the von
Mangoldt function. Then $\psi(x) \sim x$ as the real number $x$ tends to $+\infty$.

Source: the prime number theorem (J. Hadamard, 1896; C. de la Vallée Poussin, 1896). The proof
deduces $\theta(x) \sim x$ from $\pi(x) \sim x / \log x$ and uses
$\psi(x) - \theta(x) = O(\sqrt{x}) = o(x)$. -/
theorem psi_isEquivalent_id : Chebyshev.psi ~[atTop] fun x : ℝ => x := by
  have h := (Chebyshev.theta_isEquivalent_of_primeCounting_isEquivalent
    primeCounting_floor_isEquivalent).add_isLittleO Chebyshev.isLittleO_psi_sub_theta_id
  refine h.congr_left (Eventually.of_forall fun x => ?_)
  simp

/-- **Average of the von Mangoldt function.** Let $\Lambda$ be the von Mangoldt function. Then
$$\frac{1}{M} \sum_{0 \le n < M} \Lambda(n) \to 1$$
as the natural number $M$ tends to infinity.

Source: the prime number theorem (J. Hadamard, 1896; C. de la Vallée Poussin, 1896), in the
form $\psi(x) \sim x$. -/
theorem tendsto_sum_range_vonMangoldt_div :
    Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n) / M)
      atTop (𝓝 1) := by
  have hx1 : (fun x : ℝ => x) ~[atTop] fun x : ℝ => x + 1 :=
    ((IsEquivalent.refl (u := fun x : ℝ => x) (l := atTop)).add_isLittleO
      (isLittleO_const_id_atTop (1 : ℝ))).symm
  have hψ := (psi_isEquivalent_id.trans hx1).comp_tendsto tendsto_natCast_atTop_atTop
  have hne : ∀ᶠ k : ℕ in atTop, ((fun x : ℝ => x + 1) ∘ ((↑) : ℕ → ℝ)) k ≠ 0 :=
    Eventually.of_forall fun k => (Nat.cast_add_one_pos k).ne'
  have ht := (isEquivalent_iff_tendsto_one hne).mp hψ
  rw [← tendsto_add_atTop_iff_nat 1]
  refine ht.congr fun k => ?_
  simp only [Pi.div_apply, Function.comp_apply, Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
    Nat.range_succ_eq_Icc_zero]
  push_cast
  rfl

/-- **Prime number theorem on shifted dyadic ranges.** Let $\Lambda$ be the von Mangoldt
function and let $h$ be a fixed natural number. Then
$$\frac{1}{N} \sum_{N \le n < 2N} \Lambda(n + h) \to 1$$
as the natural number $N$ tends to infinity. Equivalently,
$\psi(2N + h - 1) - \psi(N + h - 1) \sim N$.

Source: the prime number theorem (J. Hadamard, 1896; C. de la Vallée Poussin, 1896); this is the
main term $N / \varphi(q)$ for $q = 1$ in the proof of Lemma 5.2 of J. Maynard, *Small gaps
between primes*, Ann. of Math. 181 (2015) 383–413. -/
theorem tendsto_sum_Ico_vonMangoldt_add_div (h : ℕ) :
    Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h)) / N)
      atTop (𝓝 1) := by
  set a : ℕ → ℝ := fun M => (∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n) / M
    with ha_def
  have h2 : Tendsto (fun N : ℕ => 2 * N + h) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id
  have h1 : Tendsto (fun N : ℕ => N + h) atTop atTop :=
    tendsto_atTop_mono (fun N => by dsimp only [id]; omega) tendsto_id
  have hc : Tendsto (fun N : ℕ => (h : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (h : ℝ)
  have hlim : Tendsto (fun N : ℕ => a (2 * N + h) * (2 + (h : ℝ) / N)
      - a (N + h) * (1 + (h : ℝ) / N)) atTop (𝓝 (1 * (2 + 0) - 1 * (1 + 0))) :=
    ((tendsto_sum_range_vonMangoldt_div.comp h2).mul (tendsto_const_nhds.add hc)).sub
      ((tendsto_sum_range_vonMangoldt_div.comp h1).mul (tendsto_const_nhds.add hc))
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hA : ((2 * N + h : ℕ) : ℝ) ≠ 0 := by positivity
  have hB : ((N + h : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_Ico_add' (fun n => ArithmeticFunction.vonMangoldt n) N (2 * N) h,
    Finset.sum_Ico_eq_sub _ (by omega)]
  simp only [ha_def]
  field_simp
  push_cast
  ring

end MathlibExt.NumberTheory.MaynardSieve
