/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BinaryTestKLConverse

open InformationTheory MeasureTheory ProbabilityTheory

-- A binary statistic of a sample is a special case of a randomized test.
example (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : ℝ → Bool) (hf : Measurable f) :=
  weak_converse_binary_test P Q (Kernel.deterministic f hf)
