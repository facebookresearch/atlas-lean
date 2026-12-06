/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.RademacherComplexity

namespace Cslib.MachineLearning.Rademacher

open scoped BigOperators

/-- The empirical Rademacher complexity of linear predictors with
`∑ j, |w j| ≤ B` on a sample of size `m` is at most
`B * R * √(2 * log (2 * n) / m)` when every feature coordinate has absolute value at most `R`.
The predictors are represented by their sample value vectors.

The feature dimension is positive, as required by the signed-coordinate formulation of the
bound. Together with the positive sample size, the coordinate bound implies `0 ≤ R`.

Source: S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
Algorithms*, Cambridge University Press, 2014. -/
public theorem_wanted rademacherComplexity_l1LinearPredictors_le {Z : Type*} {n m : ℕ}
    (φ : Z → Fin n → ℝ) (S : Fin m → Z) (B R : ℝ) (hB : 0 ≤ B)
    (hn : 0 < n) (hm : 0 < m) (hφ : ∀ i j, |φ (S i) j| ≤ R) :
    rademacherComplexity
      {v | ∃ w : Fin n → ℝ, (∑ j, |w j|) ≤ B ∧
        v = fun i => ∑ j, w j * φ (S i) j} ≤
      B * R * Real.sqrt (2 * Real.log (2 * (n : ℝ)) / (m : ℝ))

end Cslib.MachineLearning.Rademacher
