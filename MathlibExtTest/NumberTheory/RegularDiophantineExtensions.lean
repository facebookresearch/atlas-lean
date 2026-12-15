/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RegularDiophantineExtensions

open MetaMathlibExt

-- A triple whose lower root is positive: both fourth-element choices are genuine.
example : ∃ d : ℕ, 120 < d ∧ IsSquare (1*d+1) ∧ IsSquare (3*d+1) ∧ IsSquare (120*d+1) :=
  exists_larger_diophantine_fourth (a := 1) (b := 3) (c := 120) (by decide) (by decide)
    (by decide) ⟨2,rfl⟩ ⟨11,rfl⟩ ⟨19,rfl⟩

-- The regularity equation for {1,3,120} has a smaller root 8 and a larger root 1680.
example (X : ℤ) : (X + 120 - 1 - 3)^2 = 4 * (1*3+1) * (120*X+1) ↔ X = 1680 ∨ X = 8 :=
  diophantine_regularity_roots (a := 1) (b := 3) (c := 120) (r := 2) (s := 11) (t := 19)
    (by decide) (by decide) (by decide) X
