/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedGaussianSubdivisions
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory Set in
example (A : Set (EuclideanSpace ℝ (Fin 3))) (h : MeasurableSet A)
    (p : (stdGaussian _).real A = 1 / 2) := balanced_gaussian_subdivisions 3 2 (by decide) A h p
