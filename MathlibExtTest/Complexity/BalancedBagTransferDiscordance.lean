/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BalancedBagTransferDiscordance
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Enumerate the two outgoing tickets, then use the actual post-swap
-- color counts. The catalogues 4-by-12 and 6-by-8 agree in the
-- discordance pair/duplicate reports but not in centered totals.
example :
    let mark := fun (b : Bool) => if b then (1:ℚ) else 0
    let post := fun (a b : ℚ) (i j : Bool) =>
      ((a/2-mark i+mark j)/a,(b/2-mark j+mark i)/b)
    let miss := fun (p : ℚ × ℚ) => p.1*(1-p.2)+(1-p.1)*p.2
    let one := fun a b => (1:ℚ)/4+(1/8)*∑ i,∑ j,miss (post a b i j)
    let two := fun a b => (1:ℚ)/8+(1/8)*∑ i,∑ j,(miss (post a b i j))^2
    let extra := fun a b => (1:ℚ)/8*∑ i,∑ j,((post a b i j).1+(post a b i j).2-1)^2
    one 4 12=one 6 8 ∧ two 4 12=two 6 8 ∧ extra 4 12≠extra 6 8 := by
  norm_num [Fintype.sum_bool]
