/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import MathlibExt.Probability.Distributions.BinomialTypeBound

public section

open Set Filter
open scoped Topology ENNReal
open scoped ContDiff

namespace WantedExt.StatisticalMechanics

noncomputable def binaryCramerRate (m : ℝ) : ℝ :=
  (1 + m) / 2 * Real.log (1 + m) + (1 - m) / 2 * Real.log (1 - m)

noncomputable def shellMagnetization (N k : ℕ) : ℝ :=
  (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)

/-- **Binary Cramér rate function and magnetization-shell bounds.**
For $m \in [-1,1]$, define
$I(m)=\frac{1+m}{2}\log(1+m)+\frac{1-m}{2}\log(1-m)$, with $0\log 0=0$.
Its values lie in $[0,\log 2]$, and it equals the binary Kullback–Leibler divergence
of the Bernoulli law with mean $(1+m)/2$ from the Bernoulli law with mean $1/2$.
The extended-valued divergence is identified with `ENNReal.ofReal (binaryCramerRate m)`.

The function is even, continuous and strictly convex on $[-1,1]$, and smooth and
strictly convex on $(-1,1)$. It has $I(0)=0$, $I(-1)=I(1)=\log 2$, and on the interior
$I'(m)=\frac12\log\frac{1+m}{1-m}=\operatorname{artanh}(m)$ and
$I''(m)=1/(1-m^2)\ge 1$. Its derivative tends to $+\infty$ as $m\uparrow 1$ and
to $-\infty$ as $m\downarrow -1$.

For natural numbers $N\ge 1$ and $k\le N$, the magnetization
$m_k=(2k-N)/N$ lies in $[-1,1]$ and satisfies
$e^{-NI(m_k)}/(N+1)\le 2^{-N}\binom Nk\le e^{-NI(m_k)}$, including $k=0,N$.
For every real $\theta$, the supremum of $\theta m-I(m)$ over $[-1,1]$ is
$\log\cosh\theta$, attained uniquely at $m=\tanh\theta\in(-1,1)$.

Sources: S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*
(2017), Chapter 2, §2.2, Eq. (2.11) and Exercise 2.1,
<https://doi.org/10.1017/9781316882603>;
R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics* (1985), §II.3,
<https://doi.org/10.1007/978-1-4613-8533-2>;
T. M. Cover and J. A. Thomas, *Elements of Information Theory*, second edition
(2006), Chapter 11, Theorem 11.1.3, <https://doi.org/10.1002/047174882X>. -/
theorem_wanted binaryCramerRate_properties_and_shell_bounds :
    (∀ (m : ℝ), m ∈ Icc (-1) 1 → binaryCramerRate m ∈ Icc 0 (Real.log 2)) ∧
    (∀ (m : ℝ) (x p : unitInterval), m ∈ Icc (-1) 1 →
      (x : ℝ) = (1 + m) / 2 → (p : ℝ) = 1 / 2 →
      MathlibExt.InformationTheory.binaryRelativeEntropy x p =
        ENNReal.ofReal (binaryCramerRate m)) ∧
    (∀ (m : ℝ), m ∈ Icc (-1) 1 → binaryCramerRate (-m) = binaryCramerRate m) ∧
    ContinuousOn binaryCramerRate (Icc (-1) 1) ∧
    ContDiffOn ℝ ∞ binaryCramerRate (Ioo (-1) 1) ∧
    StrictConvexOn ℝ (Icc (-1) 1) binaryCramerRate ∧
    StrictConvexOn ℝ (Ioo (-1) 1) binaryCramerRate ∧
    binaryCramerRate 0 = 0 ∧
    binaryCramerRate (-1) = Real.log 2 ∧
    binaryCramerRate 1 = Real.log 2 ∧
    (∀ (m : ℝ), m ∈ Ioo (-1) 1 →
      HasDerivAt binaryCramerRate (Real.artanh m) m ∧
      Real.artanh m = 1 / 2 * Real.log ((1 + m) / (1 - m)) ∧
      HasDerivAt (deriv binaryCramerRate) (1 / (1 - m ^ 2)) m ∧
      1 ≤ 1 / (1 - m ^ 2)) ∧
    Tendsto (deriv binaryCramerRate) (𝓝[<] (1 : ℝ)) atTop ∧
    Tendsto (deriv binaryCramerRate) (𝓝[>] (-1 : ℝ)) atBot ∧
    (∀ (N k : ℕ), 1 ≤ N → k ≤ N →
      shellMagnetization N k ∈ Icc (-1) 1 ∧
      Real.exp (-(N : ℝ) * binaryCramerRate (shellMagnetization N k)) / ((N : ℝ) + 1) ≤
        (2 : ℝ)⁻¹ ^ N * (N.choose k : ℝ) ∧
      (2 : ℝ)⁻¹ ^ N * (N.choose k : ℝ) ≤
        Real.exp (-(N : ℝ) * binaryCramerRate (shellMagnetization N k))) ∧
    (∀ (θ : ℝ),
      sSup ((fun m : ℝ => θ * m - binaryCramerRate m) '' Icc (-1) 1) =
        Real.log (Real.cosh θ) ∧
      Real.tanh θ ∈ Ioo (-1) 1 ∧
      (∀ (m : ℝ), m ∈ Icc (-1) 1 →
        (θ * m - binaryCramerRate m = Real.log (Real.cosh θ) ↔ m = Real.tanh θ)))

end WantedExt.StatisticalMechanics
