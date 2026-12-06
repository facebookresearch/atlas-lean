/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

namespace WantedExt.AlgebraicGeometry.IdealSquareNorm

/-- If an ideal `D` of the ring of integers of a number field `K` satisfies `D² = (d)`
for an integer `d ≥ 0`, its absolute norm satisfies `N(D)² = dⁿ`,
`log N(D) = (n / 2) * log d`, and `-(n / 2) * log d + log N(D) = 0`,
where `n = [K : ℚ]`. Here `Ideal.absNorm` is the cardinality of the quotient for a
nonzero ideal and is zero for the zero ideal. The case `d = 0` is included, with
`Real.log 0 = 0`.

Source: M. Raynaud, *Hauteurs et isogénies*, Exposé VII, Astérisque 127 (1985),
199–234, Proposition 1.4.1 and Corollaire 1.4.2 (i), (ii), p. 205;
proof of Corollaire 2.1.3, p. 207.
http://www.numdam.org/item/AST_1985__127__199_0/ -/
public theorem_wanted absNorm_sq_and_log_of_sq_eq_span_intCast
    (K : Type*) [Field K] [NumberField K]
    (D : Ideal (NumberField.RingOfIntegers K)) (d : ℤ) (hd : 0 ≤ d)
    (hD : D ^ 2 = Ideal.span {(d : NumberField.RingOfIntegers K)}) :
    (Ideal.absNorm D : ℤ) ^ 2 = d ^ Module.finrank ℚ K ∧
      Real.log (Ideal.absNorm D : ℝ) =
        (Module.finrank ℚ K : ℝ) / 2 * Real.log (d : ℝ) ∧
      -((Module.finrank ℚ K : ℝ) / 2) * Real.log (d : ℝ) +
        Real.log (Ideal.absNorm D : ℝ) = 0

end WantedExt.AlgebraicGeometry.IdealSquareNorm
