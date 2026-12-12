/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HoldoutBooleanHypothesis
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity.Learning Finset
open scoped BigOperators

open MeasureTheory Real

example {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsProbabilityMeasure μ] (label : X → Bool) (h : Fin 3 → X → Bool) :=
  (holdout_boolean_hypothesis μ label h 200 (by decide) (1/10) (by norm_num)).2
