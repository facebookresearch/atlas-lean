/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteEntropyRadialCurvature
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I : Type*} [Fintype I] [Nonempty I] (p x : I → ℝ) (hp : ∀ i, 0 < p i)
    (hx : ∀ i, 0 < x i) :
    let A := ∑ i,p i*x i
    iteratedDeriv 2 (fun t : ℝ => (∑ i,p i*((x i+t*x i)*log (x i+t*x i))) -
      (A+t*A)*log (A+t*A)) 0 = 0 :=
  (finite_entropy_radial_curvature p x x hp hx).2.2.mpr ⟨1,by simp⟩
