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
public import MathlibExt.NumberTheory.PrimeGapBoundsHypothesesDefs

/-!
# Maynard's sieve: statements

* `IsSmoothMaynardProfile`: the smooth profiles `F` for which Maynard's sieve weights are built.
* `MaynardAsymptotics`: the existence, for every admissible set of shifts and every smooth profile,
  of non-negative weights whose two sieve sums `S₁` and `S₂` have the limits Maynard's
  Proposition 4.1 gives. This is the existential form of that proposition's conclusion, the
  hypothesis taken by
  `MathlibExt.NumberTheory.GPYMaynard.infinite_lt_primeShiftCount_of_maynard_asymptotics`. It does
  not fix the weights, so on its own it is a statement about the primes, not a sieve estimate;
  `MathlibExt.NumberTheory.MaynardSieve.maynardAsymptotics_of_level` proves it from a level of
  distribution by building Maynard's weights.

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Proposition 4.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Filter Topology MathlibExt.NumberTheory.GPYMaynard

/-- **Smooth Maynard profile.** A function $F : \mathbb{R}^k \to \mathbb{R}$ is a smooth Maynard
profile if it is infinitely differentiable, its closed support lies in the interior of Maynard's
simplex $R_k = \{x \in [0, \infty)^k : x_1 + \dots + x_k \le 1\}$, and $I_k(F) \ne 0$.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1 (which allows
piecewise differentiable profiles supported on $R_k$). -/
def IsSmoothMaynardProfile (k : ℕ) (F : (Fin k → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ tsupport F ⊆ interior (maynardSimplex k) ∧ maynardI k F ≠ 0

/-- **Weights with Maynard's sieve asymptotics at level $\theta$.** For every admissible set $H$
of $k$ non-negative integers, every smooth Maynard profile $F$ and every $\delta$ with
$0 < \delta < \theta / 2$, there are weights $w_N(n) \ge 0$ and a normalisation $B(N)$, positive
for all large $N$, with
$$\frac{1}{B(N)} \sum_{N \le n < 2N} w_N(n) \to I_k(F), \qquad
\frac{1}{B(N)} \sum_{N \le n < 2N} \Bigl(\sum_{h \in H} 1_{\mathbb{P}}(n + h)\Bigr) w_N(n) \to
\Bigl(\frac{\theta}{2} - \delta\Bigr) \sum_{m=1}^{k} J_k^{(m)}(F).$$
The weights are not fixed: this is the conclusion of Maynard's Proposition 4.1 in existential
form, not the proposition itself, which concerns his specific sieve weights.

Source: J. Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Proposition 4.1, where the
weights are his sieve weights supported on $n \equiv \nu_0 \pmod W$, with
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

end MathlibExt.NumberTheory.MaynardSieve
