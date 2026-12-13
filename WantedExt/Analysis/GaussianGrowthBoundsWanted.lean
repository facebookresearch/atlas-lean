/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import MathlibExt.Analysis.SobolevMorrey

/-!
# Gaussian bounds on spatial growth
-/

namespace WantedExt.Analysis.GaussianGrowthBoundsWanted

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem

/-- The three Gaussian spatial-growth predicates on `E n`, with exact defining conditions.
For `h : E n → ℝ`, `u : ℝ → E n → ℝ` and `I : Set ℝ`, these are:

* `HasAtMostGaussianGrowth h ↔
  ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ x : E n,
    |h x| ≤ M * Real.exp (a * ‖x‖ ^ 2)`.
* `HasUniformGaussianGrowthOn u I ↔
  ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ t ∈ I, ∀ x : E n,
    |u t x| ≤ M * Real.exp (a * ‖x‖ ^ 2)`.
* `HasGaussianUpperBoundOn u I ↔
  ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ t ∈ I, ∀ x : E n,
    u t x ≤ M * Real.exp (a * ‖x‖ ^ 2)`.

The constants are finite because they are real numbers, and nonnegative. In each uniform
bound they are chosen before time and space; the three predicates may use different constants.
The one-sided upper bound imposes no bound on `-u`. Any time set is allowed, in particular
every interval; nonemptiness, continuity and measurability are not required. -/
public structure GaussianGrowthSpec (n : ℕ) where
  /-- At most Gaussian growth of spatial data. -/
  HasAtMostGaussianGrowth : (E n → ℝ) → Prop
  /-- Absolute Gaussian growth uniform on a time set. -/
  HasUniformGaussianGrowthOn : (ℝ → E n → ℝ) → Set ℝ → Prop
  /-- One-sided Gaussian upper growth uniform on a time set. -/
  HasGaussianUpperBoundOn : (ℝ → E n → ℝ) → Set ℝ → Prop
  /-- Exact characterization of spatial growth. -/
  hasAtMostGaussianGrowth_iff (h : E n → ℝ) :
    HasAtMostGaussianGrowth h ↔
      ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ x : E n,
        |h x| ≤ M * Real.exp (a * ‖x‖ ^ 2)
  /-- Exact characterization of uniform absolute growth. -/
  hasUniformGaussianGrowthOn_iff (u : ℝ → E n → ℝ) (I : Set ℝ) :
    HasUniformGaussianGrowthOn u I ↔
      ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ t ∈ I, ∀ x : E n,
        |u t x| ≤ M * Real.exp (a * ‖x‖ ^ 2)
  /-- Exact characterization of the one-sided upper bound. -/
  hasGaussianUpperBoundOn_iff (u : ℝ → E n → ℝ) (I : Set ℝ) :
    HasGaussianUpperBoundOn u I ↔
      ∃ M a : ℝ, 0 ≤ M ∧ 0 ≤ a ∧ ∀ t ∈ I, ∀ x : E n,
        u t x ≤ M * Real.exp (a * ‖x‖ ^ 2)

/-- In every finite dimension $n$, the three Gaussian growth notions on $\mathbb R^n$, where
$\|x\|$ is the Euclidean norm. A function $h : \mathbb R^n \to \mathbb R$ has at most Gaussian
growth when there are constants $M, a \ge 0$ with $|h(x)| \le M \exp(a \|x\|^2)$ for every $x$.
A field $u(t, x)$ has Gaussian growth uniform on a set $I$ of times, any $I \subseteq \mathbb R$,
when there are constants $M, a \ge 0$ with $|u(t, x)| \le M \exp(a \|x\|^2)$ for every $t \in I$
and every $x$. It has a one-sided Gaussian upper bound on $I$ when there are constants
$M, a \ge 0$ with $u(t, x) \le M \exp(a \|x\|^2)$ for every $t \in I$ and every $x$; no bound
on $-u$ is required.

Source: Bruce K. Driver, *Analysis Tools with Applications*, part 2, UC San Diego
lecture notes, June 9, 2003, §45.1, hypothesis of Proposition 45.4, p. 952, and §45.3,
hypotheses of Theorems 45.18 and 45.20, pp. 959 and 961. -/
public def_wanted gaussian_growth_bounds (n : ℕ) : GaussianGrowthSpec n

end WantedExt.Analysis.GaussianGrowthBoundsWanted
