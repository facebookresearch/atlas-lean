/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SmallCarmichaelRange

#print axioms MetaMathlibExt.carmichael_numbers_through_2821

example : Nat.IsCarmichael 2465 :=
  (MetaMathlibExt.carmichael_numbers_through_2821 (n := 2465) (by decide)).2 (by decide)

example : ¬ Nat.IsCarmichael 2701 := fun h ↦ (by decide :
    2701 ∉ ({561, 1105, 1729, 2465, 2821} : Finset ℕ))
  ((MetaMathlibExt.carmichael_numbers_through_2821 (by decide : 2701 ≤ 2821)).1 h)
