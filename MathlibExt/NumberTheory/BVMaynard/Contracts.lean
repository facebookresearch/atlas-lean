/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.GPYMaynardSieveReduction
public import MathlibExt.NumberTheory.HardyLittlewoodPrimeTuple
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs

/-!
# Bombieri–Vinogradov and Maynard's theorem: intermediate statements

Propositions that split the proofs of the Bombieri–Vinogradov theorem and of Maynard's bounded
gaps between primes into independent parts:

* `SiegelWalfiszCharacterBound`: the Siegel–Walfisz theorem for Chebyshev's function twisted by a
  non-principal Dirichlet character of small modulus, with a power-of-logarithm saving;
* `PrimeNumberTheoremLogPowerError`: the prime number theorem for Chebyshev's function with a
  power-of-logarithm saving, which covers the principal character;
* `BombieriVinogradovBound`: the Bombieri–Vinogradov theorem in the form of
  `MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovSum`;
* `IsSmoothMaynardProfile` and `MaynardAsymptotics`: Maynard's Proposition 4.1, the asymptotics
  of the two sieve sums `S₁` and `S₂` for a smooth profile, in the form taken by
  `MathlibExt.NumberTheory.GPYMaynard.infinite_lt_primeShiftCount_of_maynard_asymptotics`.

Sources: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapters 22
and 28; J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Proposition 4.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BVMaynard

open Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **Siegel–Walfisz bound for character sums of the von Mangoldt function.** For all real
numbers $A > 0$ and $B > 0$ there are real numbers $C > 0$ and $X_0$ such that for every real
$x \ge X_0$, every integer $q \ge 1$ with $q \le (\log x)^B$ and every non-principal Dirichlet
character $\chi$ modulo $q$,
$$\Bigl|\sum_{n \le x} \chi(n) \Lambda(n)\Bigr| \le \frac{C x}{(\log x)^A},$$
where $\Lambda$ is the von Mangoldt function.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 22, display (4)
(stated there with the stronger saving $\exp(-c \sqrt{\log x})$). -/
def SiegelWalfiszCharacterBound : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B → χ ≠ 1 →
      ‖∑ n ∈ Finset.range (⌊x⌋₊ + 1), χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
        C * x / Real.log x ^ A

/-- **Prime number theorem with a power-of-logarithm error.** For every real number $A > 0$
there are real numbers $C > 0$ and $X_0$ such that every real $x \ge X_0$ satisfies
$$\Bigl|\sum_{n \le x} \Lambda(n) - x\Bigr| \le \frac{C x}{(\log x)^A},$$
where $\Lambda$ is the von Mangoldt function.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 18, display (2)
(stated there with the stronger saving $\exp(-c \sqrt{\log x})$). -/
def PrimeNumberTheoremLogPowerError : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℝ, X₀ ≤ x →
    |∑ n ∈ Finset.range (⌊x⌋₊ + 1), ArithmeticFunction.vonMangoldt n - x| ≤
      C * x / Real.log x ^ A

/-- **Bombieri–Vinogradov bound.** For every real number $A > 0$ there are a real number $C > 0$
and a natural number $x_0$ such that every natural number $x \ge x_0$ satisfies
$S(x, A) \le C x / (\log x)^A$, where $S(x, A)$ is the Bombieri–Vinogradov sum
`MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovSum`.

Source: S. Baier and L. Zhao, *Bombieri-Vinogradov Type Theorem for Sparse Sets
of Moduli*, arXiv:math/0602116, display (1.1). -/
def BombieriVinogradovBound : Prop :=
  ∀ A : ℝ, 0 < A → ∃ (C : ℝ) (x₀ : ℕ), 0 < C ∧ ∀ x : ℕ, x₀ ≤ x →
    MetaMathlibExt.NumberTheory.PrimeCounting.bombieriVinogradovSum x A ≤
      C * (x : ℝ) / (Real.log (x : ℝ)) ^ A

/-- **Smooth Maynard profile.** A function $F : \mathbb{R}^k \to \mathbb{R}$ is a smooth Maynard
profile if it is infinitely differentiable, its closed support lies in the interior of Maynard's
simplex $R_k = \{x \in [0, \infty)^k : x_1 + \dots + x_k \le 1\}$, and $I_k(F) \ne 0$.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1 (which allows
piecewise differentiable profiles supported on $R_k$). -/
def IsSmoothMaynardProfile (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ tsupport F ⊆ interior (maynardSimplex k) ∧ maynardI k F ≠ 0

/-- **Maynard's sieve asymptotics at level $\theta$.** For every admissible set $H$ of $k$
non-negative integers, every smooth Maynard profile $F$ and every $\delta$ with
$0 < \delta < \theta / 2$, there are weights $w_N(n) \ge 0$ and a normalisation $B(N) > 0$
(eventually) with
$$\frac{1}{B(N)} \sum_{N \le n < 2N} w_N(n) \to I_k(F), \qquad
\frac{1}{B(N)} \sum_{N \le n < 2N} \Bigl(\sum_{h \in H} 1_{\mathbb{P}}(n + h)\Bigr) w_N(n) \to
\Bigl(\frac{\theta}{2} - \delta\Bigr) \sum_{m=1}^{k} J_k^{(m)}(F).$$

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1, with
$R = N^{\theta/2 - \delta}$ and $B(N) = \varphi(W)^k N (\log R)^k / W^{k+1}$. -/
def MaynardAsymptotics (θ : ℝ) : Prop :=
  ∀ (k : ℕ) (H : Finset ℕ), H.card = k →
    MetaMathlibExt.IsAdmissibleFinset (H.image fun h : ℕ => (h : ℤ)) →
    ∀ F : (Fin k → ℝ) → ℝ, IsSmoothMaynardProfile k F → ∀ δ : ℝ, 0 < δ → δ < θ / 2 →
      ∃ (w : ℕ → ℕ → ℝ) (B : ℕ → ℝ), (∀ N n, 0 ≤ w N n) ∧ (∀ᶠ N in atTop, 0 < B N) ∧
        Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), w N n) / B N) atTop
          (𝓝 (maynardI k F)) ∧
        Tendsto (fun N => (∑ n ∈ Finset.Ico N (2 * N), (primeShiftCount H n : ℝ) * w N n) / B N)
          atTop (𝓝 ((θ / 2 - δ) * ∑ m, maynardJ k m F))

end MathlibExt.NumberTheory.BVMaynard
