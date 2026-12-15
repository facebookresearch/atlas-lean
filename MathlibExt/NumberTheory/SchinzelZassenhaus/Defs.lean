/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Shared definitions for Dimitrov's proof of the Schinzel–Zassenhaus conjecture

* `hedgehog β` is the union of the radial segments `[0, b]`, `b ∈ β`.
* `vandermondeAbs z` is `∏_{i < j} ‖z i - z j‖`.

Hankel determinants are written `(Matrix.hankelFin k b).det`.

Reference: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus

/-- The hedgehog with vertices $\beta$: the union of the closed segments $[0, b]$, $b \in \beta$. -/
noncomputable def hedgehog (β : Finset ℂ) : Set ℂ :=
  ⋃ b ∈ β, segment ℝ 0 b

/-- The product $\prod_{i < j} \lVert z_i - z_j \rVert$ of the pairwise distances of a configuration
$z_0, \dots, z_{N-1} \in \mathbb{C}$. -/
noncomputable def vandermondeAbs {N : ℕ} (z : Fin N → ℂ) : ℝ :=
  ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), ‖z p.1 - z p.2‖

end MathlibExt.NumberTheory.SchinzelZassenhaus
