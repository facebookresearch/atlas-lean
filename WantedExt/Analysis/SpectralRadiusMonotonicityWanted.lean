/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace WantedExt.Analysis.SpectralRadiusMonotonicityWanted

/-- For finite real square matrices with `0 ≤ A ≤ B` entrywise, every natural-number
power satisfies `A ^ k ≤ B ^ k` entrywise, and the spectral radius of `A` is at most
that of `B`. Spectral radii are taken over `ℂ` after complexifying the matrices.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition,
SIAM, 2003, §1.10, Proposition 1.26, Corollary 1.27, and Theorem 1.28.
The spectral-radius formula is
`spectrum.pow_nnNorm_pow_one_div_tendsto_nhds_spectralRadius`. -/
theorem_wanted pow_le_and_spectralRadius_le_of_nonneg {ι : Type*} [Fintype ι]
    [DecidableEq ι] (A B : Matrix ι ι ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    (∀ (k : ℕ) (i j : ι), (A ^ k) i j ≤ (B ^ k) i j) ∧
      spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal)

end WantedExt.Analysis.SpectralRadiusMonotonicityWanted
