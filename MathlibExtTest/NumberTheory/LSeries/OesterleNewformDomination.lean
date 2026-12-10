/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.NumberTheory.LSeries.OesterleNewformDomination

/-!
# Tests for Oesterlé's coefficient bound `Ψ(s) ≪ ζ(2s - 1)²`
-/

@[expose] public section

open scoped LSeries.notation

namespace MathlibExtTest.NumberTheory.LSeries.OesterleNewformDomination

open MathlibExt.NumberTheory.RamanujanExponent

/-- `(i, -i)` is a Satake pair with local exponent `0` at every residue cardinality. -/
example (N : ℝ) : IsSatakePair N 0 Complex.I (-Complex.I) := by
  simp [IsSatakePair]

/-- With `α_p = i` and `β_p = -i` at every prime, `c = c'` is Liouville's function `(-1)^Ω(m)`
(`c(p) = i² = (-i)² = -1`), and the coefficients of
`(∑ (-1)^Ω(m) m · m^{-2s})²` are bounded by those of `ζ(2s - 1)²`. -/
example (n : ℕ) :
    ‖((fun k : ℕ => if IsSquare k then
          (-1 : ℂ) ^ ArithmeticFunction.cardFactors (Nat.sqrt k) * (Nat.sqrt k : ℂ) else 0) ⍟
        (fun k : ℕ => if IsSquare k then
          (-1 : ℂ) ^ ArithmeticFunction.cardFactors (Nat.sqrt k) * (Nat.sqrt k : ℂ) else 0)) n‖ ≤
      ((fun k : ℕ => if IsSquare k then (Nat.sqrt k : ℝ) else 0) ⍟
        (fun k : ℕ => if IsSquare k then (Nat.sqrt k : ℝ) else 0)) n :=
  MetaMathlibExt.OesterleNewformDomination.psi_coeff_bound (fun _ => Complex.I)
    (fun _ => -Complex.I) (fun m => (-1 : ℂ) ^ ArithmeticFunction.cardFactors m)
    (fun m => (-1 : ℂ) ^ ArithmeticFunction.cardFactors m)
    (fun _ _ => by simp [IsSatakePair]) (by simp)
    (fun m k hm hk => by rw [ArithmeticFunction.cardFactors_mul hm hk, pow_add])
    (fun p hp => by simp [ArithmeticFunction.cardFactors_apply_prime hp]) (by simp)
    (fun m k hm hk => by rw [ArithmeticFunction.cardFactors_mul hm hk, pow_add])
    (fun p hp => by simp [ArithmeticFunction.cardFactors_apply_prime hp]) n

end MathlibExtTest.NumberTheory.LSeries.OesterleNewformDomination
