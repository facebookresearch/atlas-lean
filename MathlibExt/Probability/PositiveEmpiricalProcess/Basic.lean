/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Count multisets, multinomial masses and cover costs

A multiset over a finite type $\Omega$ is a function $A : \Omega \to \mathbb{N}$, ordered
pointwise. This file defines the count multiset of a tuple, the multinomial law of the count
multiset of independent samples, the cost of a multiset used to cover tails of positive empirical
processes, and the score of a multiset against a finite family of nonnegative weights.
-/

open Finset
open scoped NNReal Nat

namespace MathlibExt.PositiveEmpiricalProcess

@[expose] public section

variable {Ω : Type*} [Fintype Ω]

/-- **Count multiset of a tuple.** For a tuple $y \in \Omega^n$ and $x \in \Omega$,
$\operatorname{count}(y)(x) = \#\{j : y_j = x\}$ is the number of indices at which $y$ takes the
value $x$. -/
def count [DecidableEq Ω] {n : ℕ} (y : Fin n → Ω) (x : Ω) : ℕ :=
  #{j | y j = x}

/-- **Multinomial mass.** For weights $\mu : \Omega \to \mathbb{R}$, $n \in \mathbb{N}$ and a
multiset $W$ over $\Omega$, the multinomial mass is
$\frac{n!}{\prod_{x} W(x)!} \prod_{x} \mu(x)^{W(x)}$. When $\mu$ is a probability vector and
$\sum_x W(x) = n$, it is the probability that the count multiset of $n$ independent samples
from $\mu$ equals $W$. -/
noncomputable def multinomialMass (μ : Ω → ℝ) (n : ℕ) (W : Ω → ℕ) : ℝ :=
  (n ! : ℝ) / (∏ x, ((W x)! : ℝ)) * ∏ x, μ x ^ W x

/-- **Cover cost of a multiset.** For weights $\mu : \Omega \to \mathbb{R}$, $N \in \mathbb{N}$ and
a multiset $G$ over $\Omega$, the cover cost is $\prod_{x} \frac{(e N \mu(x))^{G(x)}}{G(x)!}$. -/
noncomputable def coverCost (μ : Ω → ℝ) (N : ℕ) (G : Ω → ℕ) : ℝ :=
  ∏ x, (Real.exp 1 * N * μ x) ^ G x / ((G x)! : ℝ)

/-- **Score of a multiset.** For a finite set $\Lambda$ of weight functions
$\lambda : \Omega \to [0, \infty)$ and a multiset $W$ over $\Omega$, the score is
$\max_{\lambda \in \Lambda} \sum_{x} W(x) \lambda(x)$, and $0$ when $\Lambda$ is empty. -/
noncomputable def score (Λ : Finset (Ω → ℝ≥0)) (W : Ω → ℕ) : ℝ≥0 :=
  Λ.sup fun l ↦ ∑ x, (W x : ℝ≥0) * l x

end

end MathlibExt.PositiveEmpiricalProcess
