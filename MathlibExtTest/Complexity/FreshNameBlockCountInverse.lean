/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FreshNameBlockCountInverse
import Mathlib.Tactic

open Finset
open scoped BigOperators

-- Twelve names have two different ticket weights. Six pairs and
-- four homogeneous triples give the same normalized one- and two-test
-- histograms but different block totals. Count checker tickets by name.
example :
    let w := fun i : Fin 12 => if i.val<6 then 1 else (2:ℕ)
    let other := fun k (i : Fin 12) => ∑ j,if j≠i ∧ j.val/k=i.val/k then w j else 0
    (∀ i, w i*other 3 i=2*(w i*other 2 i) ∧ w i*(other 3 i)^2=4*(w i*(other 2 i)^2)) ∧
      other 3 0≠other 2 0 := by
  intro w other; refine ⟨?_,by decide⟩; intro i; fin_cases i <;> decide
