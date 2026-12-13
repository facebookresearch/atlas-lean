/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeNameSharedAgreementPremium
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count unnormalized unanimity tickets, including all shared-source
-- and resampled-source choices. All four catalogues have 65 tickets.
example :
    let premium := fun (a b : Fin 3 → ℕ) (k : ℕ) =>
      2^(k-1)*(∑ i : Fin 3,(a i^k+b i^k))-(∑ i : Fin 3,(a i+b i)^k)
    let sparse := premium ![52,13,0] ![0,13,52]
    let moving := premium ![32,33,0] ![0,5,60]
    sparse 2=moving 2 ∧ moving 3<sparse 3 := by
  intro premium sparse moving; norm_num [sparse,moving,premium,Fin.sum_univ_succ]
