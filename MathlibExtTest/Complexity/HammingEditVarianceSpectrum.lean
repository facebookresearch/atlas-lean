/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingEditVarianceSpectrum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A : Finset I) :
    let N := (Fintype.card I : ℝ)
    let f := fun i => if i∈A then (1:ℝ) else -1
    let m := (∑ i,f i)/N
    (∑ i,(f i-m)^2)/N = 4*(A.card:ℝ)*(N-A.card)/N^2 :=
  (hamming_edit_variance_spectrum A 0).1 A
