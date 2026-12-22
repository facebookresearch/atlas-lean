/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeSitePermutationReuseInterval
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Sum signed tickets over assigned sites, without substituting any
-- moment identity. At a resampled site the independent signed ticket
-- totals add to zero; only a shared site contributes. The two rosters
-- use different ticket denominators and different reuse lotteries.
example :
    let shared := fun (w : Fin 3 → ℤ) (n : ℕ) => ∑ i : Fin 3,w i^n
    let tally := fun (w : Fin 3 → ℤ) (n : ℕ) (a b : ℤ) =>
      a*3^(n-1)*shared w n+(b-a)*(∑ i : Fin 3,w i)^n
    let x : Fin 3 → ℤ := ![-3,-3,6]; let y : Fin 3 → ℤ := ![-1,-2,3]
    let same := fun (n : ℕ) => tally x n 1 2*(686*6^n)=tally y n 243 686*(2*14^n)
    same 2 ∧ same 3 ∧ ¬same 4 := by decide
