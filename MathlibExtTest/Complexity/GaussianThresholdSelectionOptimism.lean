/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianThresholdSelectionOptimism
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory MeasureTheory

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (μ ν : ℝ) (h : HasLaw X (gaussianReal μ 1) P)
    (g : HasLaw Y (gaussianReal ν 1) P) (mX : Measurable X) (mY : Measurable Y)
    (ind : IndepFun X Y P) :
    0 < (∫ ω,if Y ω<X ω then X ω-μ else 0 ∂P)+(∫ ω,if X ω<Y ω then Y ω-ν else 0 ∂P) := by
  have a := (gaussian_threshold_selection_optimism (I := Unit) P (fun _ => μ) (fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => X) (fun _ => Y) (fun _ => h) (fun _ => mY)
    (fun _ => ind.symm)).2.1
  have b := (gaussian_threshold_selection_optimism (I := Unit) P (fun _ => ν) (fun _ => 1)
    (fun _ => one_ne_zero) (fun _ => Y) (fun _ => X) (fun _ => g) (fun _ => mX)
    (fun _ => ind)).2.1
  simpa using add_pos a b
