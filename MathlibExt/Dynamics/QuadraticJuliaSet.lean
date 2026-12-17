/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The filled Julia set and the Julia set of `z ↦ z ^ 2 + c`

The filled Julia set of the quadratic polynomial `z ↦ z ^ 2 + c` is the set of points with bounded
forward orbit, and its Julia set is the boundary of the filled Julia set. These definitions were
moved unchanged out of
`WantedExt/Dynamics/NowhereDenseJuliaSetPositiveAreaAMR52Problem0041Wanted.lean`, so that proved
libraries can use them. They are distinct from the Julia set of `z ↦ z ^ 2 + e^{2πiα} z` in
the statements of Milnor's problems on Cremer points, which is parametrized by the rotation number
at the fixed point `0`.

Source: M. Lyubich, Stony Brook - Open Problems in Dynamical Systems (1992), problem P1, and
J. Milnor (ed.), Problems in holomorphic dynamics (Stony Brook, 1992), arXiv:math/9205209,
https://www.math.stonybrook.edu/open-problems-dynamical-systems. UnsolvedMath records UM-05300041
and UM-05300038, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Dynamics.NowhereDenseJuliaSetPositiveAreaAMR52Problem0041Wanted

/-- The filled Julia set of `z ↦ z ^ 2 + c`: the points whose forward orbit is bounded. -/
def filledJuliaSet (c : ℂ) : Set ℂ :=
  {z | ∃ R : ℝ, ∀ k : ℕ, ‖(fun w => w ^ 2 + c)^[k] z‖ ≤ R}

/-- The Julia set of `z ↦ z ^ 2 + c`: the boundary of its filled Julia set. -/
noncomputable def juliaSet (c : ℂ) : Set ℂ :=
  frontier (filledJuliaSet c)

end MathlibExt.Dynamics.NowhereDenseJuliaSetPositiveAreaAMR52Problem0041Wanted
