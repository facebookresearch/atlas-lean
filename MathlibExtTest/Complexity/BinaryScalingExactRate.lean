/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryScalingExactRate
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b c d x : ℝ) (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d) (px : 0<x)
    (rankOne : a*d=b*c) : x*(b/(a*x+b)+d/(c*x+d))/(a*x/(a*x+b)+c*x/(c*x+d))=Real.sqrt (b*d/(a*c))
      := by
  exact (binary_scaling_exact_rate a b c d pa pb pc pd).2.2.2.mpr rankOne x px
