/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TranslationBlindCubicDistance
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Check the mask encoding against the parity of the three coordinatewise
-- products and the cubic monomial, independently of the disagreement census.
example (i j : Fin 8) :
    let x := BitVec.ofNat 3 i.val; let y := BitVec.ofNat 3 j.val
    let b := (![0,170,204,102,240,90,60,150] : Fin 8 → BitVec 8) i
    let dot := ((x.getLsbD 0 && y.getLsbD 0) ^^ (x.getLsbD 1 && y.getLsbD 1)) ^^
      (x.getLsbD 2 && y.getLsbD 2)
    b.getLsbD j.val=dot ∧ (b ^^^ 128).getLsbD j.val=
      (dot ^^ (y.getLsbD 0 && y.getLsbD 1 && y.getLsbD 2)) := by
  fin_cases i <;> fin_cases j <;> decide
