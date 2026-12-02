/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.EndOfTheLine
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace WantedExt.TheoryOfComputation.EndOfMeteredLine

/-- **END-OF-METERED-LINE is total.** Given successor and predecessor maps on n-bit strings
and a meter taking values from `0` through `2 ^ n`, with `P 0 = 0`, `S 0 ≠ 0`, and `V 0 = 1`,
there is an END-OF-LINE defect, another vertex claiming meter value `1`, or a forward or
backward meter miscount. Meter differences are taken in the integers.

This is a semantic generalization of the Boolean-circuit formulation: `S`, `P`, and `V`
are arbitrary maps, so circuit evaluations are instances. The intended odometer behavior
along the line from `0` is not a hypothesis. The graph is
`MathlibExt.Computability.EndOfTheLine.Adj S P`, and totality already follows from
`MathlibExt.Computability.EndOfTheLine.exists_solution`.

Source: Pavel Hubáček and Eylon Yogev, "Hardness of Continuous Local Search: Query Complexity
and Cryptographic Lower Bounds", SODA (2017), SIAM Journal on Computing (2020), ECCC TR16-063. -/
theorem_wanted exists_solution (n : ℕ)
    (S P : (Fin n → Fin 2) → (Fin n → Fin 2))
    (V : (Fin n → Fin 2) → Fin (2 ^ n + 1))
    (hP : P 0 = 0) (hS : S 0 ≠ 0) (hV : (V 0).val = 1) :
    ∃ x : Fin n → Fin 2,
      (P (S x) ≠ x ∨ (S (P x) ≠ x ∧ x ≠ 0)) ∨
      (x ≠ 0 ∧ (V x).val = 1) ∨
      ((0 < (V x).val ∧ ((V (S x)).val : ℤ) - ((V x).val : ℤ) ≠ 1) ∨
        (1 < (V x).val ∧ ((V x).val : ℤ) - ((V (P x)).val : ℤ) ≠ 1))

end WantedExt.TheoryOfComputation.EndOfMeteredLine
