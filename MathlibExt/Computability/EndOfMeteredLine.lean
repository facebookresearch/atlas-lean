/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.EndOfTheLine
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic

/-!
# END-OF-METERED-LINE

Hubáček and Yogev's END-OF-METERED-LINE problem (ECCC TR16-063, Definition 4.1) extends an
END-OF-THE-LINE instance on `n`-bit strings by a meter `V`, meant to count the steps along the
line from the all-zero string, and accepts every witnessed miscount as a solution. This module
defines the instances and their solutions, using the END-OF-THE-LINE graph
`MathlibExt.Computability.EndOfTheLine.Adj`, and proves that every instance has a solution.

The maps are arbitrary functions rather than Boolean circuits, so the evaluations of circuits are
instances; circuits, encodings and the class EOPL are not formalized here.

## References

* P. Hubáček and E. Yogev, "Hardness of continuous local search: query complexity and
  cryptographic lower bounds", SODA (2017); SIAM J. Comput. (2020); ECCC TR16-063,
  Definition 4.1.
-/

@[expose] public section

namespace MathlibExt.Computability.EndOfMeteredLine

open EndOfTheLine

/-- **END-OF-METERED-LINE instances.** An instance on `n`-bit strings (`Fin n → Fin 2`) consists
of a successor map `S`, a predecessor map `P` and a meter `V` with values `0, 1, …, 2 ^ n`, such
that `P 0 = 0`, `S 0 ≠ 0` and `V 0 = 1`, where `0` is the all-zero string. The maps are arbitrary
functions, so the evaluations of Boolean circuits are instances.

Source: P. Hubáček and E. Yogev, ECCC TR16-063, Definition 4.1. -/
structure Instance (n : ℕ) where
  /-- The successor map. -/
  S : (Fin n → Fin 2) → Fin n → Fin 2
  /-- The predecessor map. -/
  P : (Fin n → Fin 2) → Fin n → Fin 2
  /-- The meter, with values `0, 1, …, 2 ^ n`. -/
  V : (Fin n → Fin 2) → Fin (2 ^ n + 1)
  /-- The predecessor of the all-zero string is itself. -/
  P_zero : P 0 = 0
  /-- The successor of the all-zero string is another string. -/
  S_zero : S 0 ≠ 0
  /-- The all-zero string has meter value `1`. -/
  V_zero : (V 0).val = 1

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- **END-OF-METERED-LINE.** For an instance `I` (maps `S`, `P` on `n`-bit strings and a meter
`V` with values `0, 1, …, 2 ^ n`, with `P 0 = 0`, `S 0 ≠ 0` and `V 0 = 1`), an `n`-bit string `x`
is a solution when one of the following holds:

1. an END-OF-THE-LINE solution: in the graph `Adj S P`, `x` has no outgoing edge (equivalently
   `P (S x) ≠ x`), or `x ≠ 0` and `x` has no incoming edge (equivalently `S (P x) ≠ x`);
2. a second start: `x ≠ 0` and `V x = 1`;
3. a miscount: `0 < V x` and `V (S x) - V x ≠ 1`, or `1 < V x` and `V x - V (P x) ≠ 1`, with
   meter differences taken in the integers.

The intended meter is an odometer for the line from `0` (`V x = i` exactly when
`x = S^(i - 1) 0`); this is not a hypothesis, and every witnessed deviation is a solution.

Source: P. Hubáček and E. Yogev, ECCC TR16-063, Definition 4.1. -/
def IsSolution (x : Fin n → Fin 2) : Prop :=
  ((∀ y, ¬ Adj I.S I.P x y) ∨ ((∀ y, ¬ Adj I.S I.P y x) ∧ x ≠ 0)) ∨
    (x ≠ 0 ∧ (I.V x).val = 1) ∨
    ((0 < (I.V x).val ∧ ((I.V (I.S x)).val : ℤ) - (I.V x).val ≠ 1) ∨
      (1 < (I.V x).val ∧ ((I.V x).val : ℤ) - (I.V (I.P x)).val ≠ 1))

instance (x : Fin n → Fin 2) : Decidable (I.IsSolution x) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **END-OF-METERED-LINE is total.** Every END-OF-METERED-LINE instance `I` has a solution: some
`n`-bit string `x` satisfies `I.IsSolution x`.

Source: P. Hubáček and E. Yogev, ECCC TR16-063, Definition 4.1. -/
theorem exists_isSolution : ∃ x, I.IsSolution x := by
  obtain ⟨x, hx⟩ := exists_solution I.S I.P 0 I.P_zero I.S_zero
  refine ⟨x, Or.inl ?_⟩
  rcases hx with h | ⟨h, h0⟩
  · exact Or.inl (forall_not_adj_iff.mpr h)
  · exact Or.inr ⟨forall_not_adj_to_iff.mpr h, h0⟩

end Instance

end MathlibExt.Computability.EndOfMeteredLine
