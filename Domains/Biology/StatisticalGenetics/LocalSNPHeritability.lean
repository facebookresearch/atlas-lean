/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Local SNP heritability estimator and its variance -/

@[expose] public section

namespace WantedExt.Biology.LocalSNPHeritabilityWanted

/-- For natural numbers $n$ and $r$, a real $p \times p$ matrix $A$ and a vector
$b \in \mathbb R^p$, the number $(n b^{\top} A b - r) / (n - r)$, taken to be $0$ when $n = r$.
Shi, Kichaev and Pasaniuc's estimator of local SNP heritability is this number with $A = V^{-1}$
for an invertible LD matrix $V$ and $r = p$ (their Equation 5), or, for an LD matrix $V$ of rank
$q$, with $A$ the Moore–Penrose inverse of $V$ and $r = q$. -/
noncomputable def heritabilityEstimator {p : ℕ} (n r : ℕ)
    (A : Matrix (Fin p) (Fin p) ℝ) (b : Fin p → ℝ) : ℝ :=
  ((n : ℝ) * A.toQuadraticForm' b - r) / ((n : ℝ) - r)

/-- For natural numbers $n$ and $p$ and a real $h$, the number
$(n / (n - p))^2 (2p(1 - h)/n + 4h)(1 - h)/n$, taken to be $0$ when $n = p$ or $n = 0$.
Shi, Kichaev and Pasaniuc give it (their Equation 6, with $h$ the local heritability, written
$h^2$ there) as the variance of their estimator under the normal approximation of the marginal
effect estimates. -/
noncomputable def heritabilityVariance (n p : ℕ) (h : ℝ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - p)) ^ 2 *
    (2 * (p : ℝ) * (1 - h) / n + 4 * h) * (1 - h) / n

end WantedExt.Biology.LocalSNPHeritabilityWanted
