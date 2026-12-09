/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Bounds.Defs

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.GaudronRemondInterpolationPolynomial

open Polynomial
open scoped BigOperators

/-- **Bounds for the interpolation polynomial.** Let $S$ be a positive natural number and
$P = \prod_{j = 1 - S}^{S - 1} (X - j) \in \mathbb{Z}[X]$. Then
$P(S) = (2S - 1)! = -P(-S)$. For every real $t$ with $|t| \le S$,
$(S - 1)!^2 \pi^{-1} |\sin(\pi t)| \le |P(t)|$. For every complex $z$ with
$\min(|z|, 2|z - 1|, 2|z + 1|) \le 1$,
$|P(z)| \le (S - 1)!^2 \pi^{-1} \sinh(\pi)$. For every integer $k$ and real
$\rho \ge 0$, the minimum of $|P(z)|$ on $|z - k| = \rho$ is
$\min(|P(k + \rho)|, |P(k - \rho)|)$. The last conclusion uses `IsLeast` to include
attainment, also when $\rho = 0$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
Comment. Math. Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>, read in
arXiv:1105.1230v1, Lemme 5.2, p. 15, <https://arxiv.org/abs/1105.1230v1>. -/
theorem_wanted interpolation_polynomial_bounds (S : ℕ) (hS : 1 ≤ S) (P : ℤ[X])
    (hP : P = ∏ j ∈ Finset.Ioo (-(S : ℤ)) (S : ℤ), (X - C j)) :
    (P.eval (S : ℤ) = (Nat.factorial (2 * S - 1) : ℤ) ∧
      (Nat.factorial (2 * S - 1) : ℤ) = -P.eval (-(S : ℤ))) ∧
    (∀ t : ℝ, |t| ≤ (S : ℝ) →
      (Nat.factorial (S - 1) : ℝ) ^ 2 * Real.pi⁻¹ * |Real.sin (Real.pi * t)| ≤
        |aeval t P|) ∧
    (∀ z : ℂ, min (min ‖z‖ (2 * ‖z - 1‖)) (2 * ‖z + 1‖) ≤ 1 →
      ‖aeval z P‖ ≤ (Nat.factorial (S - 1) : ℝ) ^ 2 * Real.pi⁻¹ * Real.sinh Real.pi) ∧
    (∀ (k : ℤ) (ρ : ℝ), 0 ≤ ρ →
      IsLeast ((fun z : ℂ => ‖aeval z P‖) '' {z : ℂ | ‖z - (k : ℂ)‖ = ρ})
        (min |aeval ((k : ℝ) + ρ) P| |aeval ((k : ℝ) - ρ) P|))

end WantedExt.AlgebraicGeometry.GaudronRemondInterpolationPolynomial
