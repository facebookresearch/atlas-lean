/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SelmerTwistedCubeCoefficient

#print axioms AdjoinRoot.selmer_twisted_cube_coefficient_descent

open Polynomial AdjoinRoot

-- The zero triple has zero quadratic coefficient.
example :
    let f : ℤ[X] := X ^ 3 - C 6; let t := root f
    let z := (t - 2) * (t - 1) * (((0 : ℤ) : AdjoinRoot f) + (0 : ℤ) * t + (0 : ℤ) * t ^ 2) ^ 3
    (modByMonicHom (show f.Monic by dsimp [f]; monicity!) z).coeff 2 = 0 := by
  intro f t z
  exact (selmer_twisted_cube_coefficient_descent 0 0 0).2.2 ⟨rfl, rfl, rfl⟩

-- The signed triple (-1, 1, 1) has quadratic coefficient 32.
example :
    let f : ℤ[X] := X ^ 3 - C 6; let t := root f
    let z := (t - 2) * (t - 1) * (((-1 : ℤ) : AdjoinRoot f) + (1 : ℤ) * t + (1 : ℤ) * t ^ 2) ^ 3
    (modByMonicHom (show f.Monic by dsimp [f]; monicity!) z).coeff 2 = 32 := by
  intro f t z
  exact (selmer_twisted_cube_coefficient_descent (-1) 1 1).1.trans (by norm_num)
