/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.ComputerScience.DiscreteGaussian
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

/-- **Banaszczyk's shifted Gaussian tail bound.** Let `L` be a full-rank lattice in a
finite-dimensional real inner-product space `E` of dimension `n = finrank ℝ E`
(including `n = 0`), let `s > 0`, let `v` be any shift, and let
`c > 1 / √(2π)`. The zero-centered Gaussian mass of the tail
`{x ∈ L - v : ‖x‖ > c * s * √n}` is strictly less than
`(c * √(2πe) * e^(-πc²))^n` times the zero-centered mass of `L`.
At $c = 1$ the factor is below $(1/4)^n$ for $n \ge 1$.
Banaszczyk (1993, Lemma 1.5) proves this bound for `v ∈ L` and, for arbitrary
`v`, with an extra factor `2` on the right; the factor-free form for every shift
stated here follows from the two steps of the proof sketch, both of which hold
for every `v`.

Sources: W. Banaszczyk, "New Bounds in Some Transference Theorems in the Geometry of
Numbers", Mathematische Annalen 296, 1993; D. Micciancio and O. Regev,
"Worst-Case to Average-Case Reductions Based on Gaussian Measures", SIAM Journal on
Computing 37(1), 2007; O. Regev, "On Lattices, Learning with Errors, Random Linear
Codes, and Cryptography", Journal of the ACM 56(6), 2009. -/
theorem_wanted banaszczykTailBound_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (s : ℝ) (hs : 0 < s) (v : E) (c : ℝ)
    (hc : 1 / Real.sqrt (2 * Real.pi) < c) :
    (gaussianMass s 0
        {x : E | x + v ∈ (L : Set E) ∧
          c * s * Real.sqrt (Module.finrank ℝ E : ℝ) < ‖x‖} <
      (ENNReal.ofReal
        (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2))) ^
        Module.finrank ℝ E *
        gaussianMass s 0 (L : Set E)) ∧
      ∀ n : ℕ, 1 ≤ n →
        ((1 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
          Real.exp (-Real.pi * (1 : ℝ) ^ 2)) ^ n < (1 / 4 : ℝ) ^ n

end Cslib.Crypto.DiscreteGaussian

end
