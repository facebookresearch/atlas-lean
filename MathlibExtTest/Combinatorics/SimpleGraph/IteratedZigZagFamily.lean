/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.IteratedZigZagFamily
meta import MathlibExt.Combinatorics.SimpleGraph.IteratedZigZagFamily

/-! # Recursive edge evaluation with nonconstant endpoints and reverse labels -/

namespace IteratedZigZagFamilyTests

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

private abbrev Two := Bool × Bool
private abbrev Four := Two × Two
private abbrev Eight := Four × Four
private def z : Four := ((false, false), (false, false))
private def u : Four := ((true, false), (false, true))

-- Exchange the first cloud bit with the incoming label. This is an involution, not an
-- identity oracle; these small examples test evaluation rather than base expansion.
private def H : RotationMap Four Bool where
  rot p := (((p.2, p.1.1.2), p.1.2), p.1.1.1)
  rot_rot _ := rfl

private def T : RotationMap Eight Bool where
  rot p := (((H.rot (p.1.1, p.2)).1, p.1.2), (H.rot (p.1.1, p.2)).2)
  rot_rot _ := rfl

private def p : ZigZagFamilyVertex Four 1 × Two := ((z, u), (true, false))
private def q : ZigZagFamilyVertex Four 1 × Two :=
  ((((true, false), (false, false)), ((false, false), (true, false))), (false, true))

#guard evalSquaredFamily H (Equiv.refl _) 1 p == (6, q)
#guard evalSquaredFamily H (Equiv.refl _) 1 q == (6, p)

private def s : TensorFamilyVertex Eight 1 × Two := ((((z, z), (u, z)), (u, u)), (true, false))
private def w : TensorFamilyVertex Eight 1 × Two :=
  ((((z, z), (u, z)), (((false, false), (false, true)), u)), (true, true))

private local instance : BEq (TensorFamilyVertex Eight 1) :=
  inferInstanceAs (BEq ((Eight × Eight) × Eight))

#guard evalTensorFamily T (Equiv.refl _) 1 s == (10, w)
#guard evalTensorFamily T (Equiv.refl _) 1 w == (10, s)

-- Flat storage really is in predecessor-left, predecessor-right, final-cloud order.
example : tensorVertexCoordinates Eight 1 s.1 (0 : Fin 3) = (z, z) ∧
    tensorVertexCoordinates Eight 1 s.1 (1 : Fin 3) = (u, z) ∧
    tensorVertexCoordinates Eight 1 s.1 (2 : Fin 3) = (u, u) := by decide +kernel

-- At depth four ordinary calls cost 62 for five cloud symbols, versus 682 for 31 symbols
-- with the tensor trick. These counts hold for all inputs, not just for one test vector.
example (p : ZigZagFamilyVertex Four 4 × Two) :
    (evalSquaredFamily H (Equiv.refl _) 4 p).1 = 62 := by
  have h := (evalSquaredFamily_spec H (Equiv.refl _) 4 p).2
  omega

example (p : TensorFamilyVertex Eight 4 × Two) :
    (evalTensorFamily T (Equiv.refl _) 4 p).1 = 682 := by
  have h := (evalTensorFamily_spec T (Equiv.refl _) 4 p).2
  omega

end IteratedZigZagFamilyTests
