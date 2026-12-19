/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenMarkPreparationRosters
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count names separately rather than assigning the seed its two-mode
-- mixture directly. Uniform seeding of 8 names agrees at every depth
-- with ordinary seeding of a different, 9-name source.
example :
    let small := fun i : Fin 8 => if i.val<4 then (1/12:ℚ) else 1/6
    let big := fun i : Fin 9 => if i.val<6 then (1/12:ℚ) else 1/6
    (∑ i,small i)=1 ∧ (∑ i,big i)=1 ∧ ∀ n : ℕ,
      (∑ i,(1/8:ℚ)*(1-small i)^n)=∑ i,big i*(1-big i)^n := by
  intro small big; refine ⟨by norm_num [small,Fin.sum_univ_succ],
    by norm_num [big,Fin.sum_univ_succ],?_⟩
  intro n; norm_num [small,big,Fin.sum_univ_succ]; ring
