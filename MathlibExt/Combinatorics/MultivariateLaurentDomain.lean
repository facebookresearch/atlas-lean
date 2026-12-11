/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Absolute convergence of multivariate Laurent series -/

@[expose] public section

namespace MultivariateLaurent

/-- The domain of absolute convergence of a multivariate Laurent series with complex
coefficients `b` indexed by the full lattice `ℤⁿ`. It is the interior, relative to the product
of `n` punctured complex planes, of the points `z` where the family of real numbers
$\lvert b_k \prod_{i=1}^n z_i^{k_i}\rvert$ is summable over all `k`. The exponents are
integers and `Summable` does not impose an order on the lattice.

Source: Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in
Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1,
Definition 6.3 and preceding conventions (pp. 151–152),
https://acsvproject.com/PemantleWilsonMelczer23.pdf. -/
noncomputable def absoluteConvergenceDomain {n : ℕ} (b : (Fin n → ℤ) → ℂ) :
    Set (Fin n → {z : ℂ // z ≠ 0}) :=
  interior {z | Summable fun k : Fin n → ℤ => ‖b k * ∏ i, (z i : ℂ) ^ k i‖}

end MultivariateLaurent
