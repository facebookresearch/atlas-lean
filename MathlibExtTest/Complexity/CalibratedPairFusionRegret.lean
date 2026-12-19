/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CalibratedPairFusionRegret
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Recover the single checkerboard degree of freedom from the actual four
-- marginal calibration equations. Each H is the signed outcome mass scaled
-- by four, in cells ++,+−,−+,−− respectively.
example (H : Fin 4 → ℝ) (a b : ℝ) (p : H 0+H 1=2*a) (q : H 2+H 3= -2*a)
    (r : H 0+H 2=2*b) :
    ∃ c : ℝ,H=![a+b+c,a-b-c,-a+b-c,-a-b+c] := by
  refine ⟨H 0-a-b,?_⟩; funext i; fin_cases i <;> dsimp <;> linarith only [p,q,r]
