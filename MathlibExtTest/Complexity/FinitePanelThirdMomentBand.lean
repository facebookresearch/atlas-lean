/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FinitePanelThirdMomentBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- The two contact laws on five bits give identical first/pair readings but
-- different triple-success probabilities. Use sampling without replacement.
example :
    let lo := (![11,0,0,10,15,0] : Fin 6 → ℚ); let hi := (![0,15,10,0,0,11] : Fin 6 → ℚ)
    let read := fun (w : Fin 6 → ℚ) (j : ℕ) => ∑ i,w i*(i.val.choose j:ℚ)/(36*(5:ℕ).choose j)
    read lo 1=1/2 ∧ read hi 1=1/2 ∧ read lo 2=1/3 ∧ read hi 2=1/3 ∧
      read lo 3=7/36 ∧ read hi 3=11/36 := by
  intro lo hi read; norm_num [lo,hi,read,Fin.sum_univ_succ,Nat.choose]
