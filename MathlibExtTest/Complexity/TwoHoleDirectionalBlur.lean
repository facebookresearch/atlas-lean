/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoHoleDirectionalBlur
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The two fits at one member of the ambiguous family actually predict
-- different one-step intermediate histograms, although their stopped outputs
-- agree. Mixture weights below are probabilities of stopping after zero jumps.
example :
    let y : Fin 7 → ℝ := fun i => ![1,2,6,2,5,4,5] i/25
    let p := fun a b : ℝ => fun i : Fin 7 => (y i-a*y (i-1)-b*y (i+1))/(1-a-b)
    let once := fun a b : ℝ => fun i : Fin 7 =>
      (1-a-b)*p a b i+a*p a b (i-1)+b*p a b (i+1)
    once (1/13) (4/13) 0≠once (2/31) (10/31) 0 ∧
      p (1/13) (4/13) 0=0 ∧ p (2/31) (10/31) 0>0 := by
  have idx : (-1-1 : Fin 7)=5 := by decide
  norm_num [idx]
