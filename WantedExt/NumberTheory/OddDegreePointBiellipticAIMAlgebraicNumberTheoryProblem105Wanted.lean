/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# An odd-degree point on Skorobogatov's bielliptic surface (AIM rational points, Problem 20)

AIM workshop Rational and integral points on higher dimensional varieties, Problem 20
(Colliot-Thélène): with `p(t) = 3(t⁴ - 54t² - 117t - 243)`, the system `y² = p(t)(x² + 1)`, `z² =
p(t)(x² + 2)` has no rational point although its Brauer-Manin set is nonempty (Skorobogatov). Is
`X(k) ≠ ∅` for some number field `k` of odd degree?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.NumberTheory.NumberField.Basic
public import MathlibExt.NumberTheory.SkorobogatovBiellipticOddDegreePoint

@[expose] public section

namespace MathlibExt.NumberTheory.OddDegreePointBiellipticAIMAlgebraicNumberTheoryProblem105Wanted

/-!
Source: AIM workshop Rational and integral points on higher dimensional varieties (2002), problem
list, https://aimath.org/WWN/qptsurface2/qptsurface2.pdf, Problem 20 (J.-L. Colliot-Thélène).
UnsolvedMath record UM-20000453 (`AIM-ALGEBRAIC_NUMBER_THEORY-0105`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

The statement asks for a point of the displayed affine system over a number field of odd degree. The
quartic `t⁴ - 54t² - 117t - 243` has no rational root and no factorization into integral quadratics,
so it is irreducible over `ℚ` and has no root in a field of odd degree; the quadratics `x² + 1` and
`x² + 2` have no root there either. Hence every such point has `y z ≠ 0`, and degenerate solutions
cannot witness the statement. Creutz writes the surface as `(x² + 1) ỹ² = (x² + 2) z̃² = p(t)`,
which becomes this system under `y = (x² + 1) ỹ`, `z = (x² + 2) z̃`.
-/

end MathlibExt.NumberTheory.OddDegreePointBiellipticAIMAlgebraicNumberTheoryProblem105Wanted
