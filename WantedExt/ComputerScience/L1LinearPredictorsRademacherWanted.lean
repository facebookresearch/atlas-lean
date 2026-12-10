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

/-- For `0 ≤ B`, positive feature dimension `n` and sample size `m ≥ 1`, the empirical
Rademacher complexity of the sample value vectors of linear predictors with `∑ j, |w j| ≤ B` is
at most `B * R * √(2 * log (2 * n) / m)` whenever every sampled feature coordinate has absolute
value at most `R`.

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
