/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeDrawSingletonBadges
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Count the ordered label triples with their actual integer ticket weights.
-- Moving the heavy label in the four-label roster keeps every badge bin
-- at size three; the size-four frequency at the first label changes.
example :
    let count := fun (p : Fin 4 → ℕ) (k : Fin 4) => ∑ a,∑ b,∑ c,
      if [a,b,c].count k=1 then p a*p b*p c else 0
    let p : Fin 4 → ℕ := ![4,1,1,1]; let q : Fin 4 → ℕ := ![1,4,1,1]
    (∀ k,count p k=count q k) ∧ 4*p 0*(7-p 0)^3≠4*q 0*(7-q 0)^3 := by
  intro count p q; refine ⟨?_,by decide⟩; intro k; fin_cases k <;> decide
