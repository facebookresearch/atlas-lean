/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EulerDiophantineQuadruples

open MetaMathlibExt

example : DiophantineMTuple {3,8,21,2080} :=
  (fibonacci_diophantine_quadruples (k := 2) (by decide)).2

example : ∀ a ∈ ({1,3,8,120} : Finset ℕ), ∀ b ∈ ({1,3,8,120} : Finset ℕ),
    a < b → IsSquare (a*b+1) := fermat_diophantine_quadruple.2.2
