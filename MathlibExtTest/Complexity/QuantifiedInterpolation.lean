/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.QuantifiedInterpolation
meta import MathlibExt.Complexity.QuantifiedInterpolation

open ComplexityTheory.QuantifiedInterpolation

-- Equality on two bits, extended to an integer polynomial. At x=2, multiplying its
-- endpoint values for y gives -2. Interpolation in x must change that off-cube value.
private def eqExt (x : Fin 2 → ℤ) := (1 - x 0) * (1 - x 1) + x 0 * x 1
private def offCube (_ : Fin 2) : ℤ := 2
private def forallExists : List (Bool × Fin 2) := [(false,1),(true,0)]
private def existsForall : List (Bool × Fin 2) := [(true,1),(false,0)]

#guard eliminate true 1 eqExt offCube = -2
#guard sweep [0] (eliminate true 1 eqExt) offCube = 0
#guard (reduce forallExists eqExt).1 offCube = 1
#guard (reduce existsForall eqExt).1 offCube = 0
#guard (reduce forallExists eqExt).2 = 4
#guard truth forallExists (fun x ↦ x 0 == x 1) (fun _ ↦ false)
#guard !(truth existsForall (fun x ↦ x 0 == x 1) (fun _ ↦ false))
-- Existential arithmetization is an integer sum, not a Boolean OR as a numeric value.
#guard (reduce [(false,(0 : Fin 1))] (fun _ ↦ (1 : ℤ))).1 (fun _ ↦ 8) = 2

-- The full sweep works even when the starting function is not separately affine.
example (i : Fin 2) : LineDegree (sweep (List.finRange 2) (fun x : Fin 2 → ℤ ↦ x 0 ^ 6)) i 1 :=
  (prepare _).1 i
