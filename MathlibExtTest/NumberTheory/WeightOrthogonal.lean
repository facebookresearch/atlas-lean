/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WeightOrthogonal

open MetaMathlibExt

private def rows (i : Fin 2) (j : Fin 6) : ZMod 2 :=
  if i = 0 then (if j ∈ ({0, 1, 4} : Finset (Fin 6)) then 1 else 0)
  else if j ∈ ({1, 2, 5} : Finset (Fin 6)) then 1 else 0

-- The first four coordinates meet each row in exactly two of its three ones.
example :
    let w : Fin 6 → ZMod 2 := fun j => if j.val < 4 then 1 else 0
    (Finset.univ.filter fun j => w j = 1).card = 4 ∧ ∀ i, ∑ j, w j * rows i j = 0 := by
  decide

example : ∃ w : Fin 6 → ZMod 2, (Finset.univ.filter fun j => w j = 1).card = 4 ∧
    ∀ i, ∑ j, w j * rows i j = 0 :=
  exists_weight_orthogonal (a := 2) (m := 4) (by decide) (by decide) rows
