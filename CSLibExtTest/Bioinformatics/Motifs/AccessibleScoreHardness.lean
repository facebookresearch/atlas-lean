/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Motifs.AccessibleScoreHardness

/-!
# Tests of the hardness of exact P-values and thresholds

The main theorem gives the normalization of the two-letter background, the reductions, and the
conditional hardness.
-/

open WantedExt.Biology.AccessibleScoreWanted Cslib.Complexity

-- The background with `true` probability `1/2` is a distribution on `Bool`.
example : MathlibExt.Probability.FiniteDist.IsDist (binaryBackground 1 2) :=
  (pValue_threshold_not_polyTime.1 1 2 (by norm_num) (by norm_num)).1

-- Every word has positive probability under it.
example : 0 < Cslib.Bioinformatics.Motifs.PWM.bgLik (binaryBackground 1 3)
    (fun _ : Fin 4 => true) :=
  (pValue_threshold_not_polyTime.1 1 3 (by norm_num) (by norm_num)).2.1 4 _

-- Hardness of the exact tail, and of the uniform threshold, unless `P = NP`.
example : P ≠ NP → ¬ ∃ f : List Bool → ℕ × ℕ, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    ExactPValue 1 2 f :=
  (pValue_threshold_not_polyTime.1 1 2 (by norm_num) (by norm_num)).2.2.2

example : P ≠ NP → ¬ ∃ f : List Bool × (ℕ × ℕ) → Bool × ℕ,
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧ ExactUniformThreshold f :=
  pValue_threshold_not_polyTime.2.2

example : UniformThresholdReduction := pValue_threshold_not_polyTime.2.1
