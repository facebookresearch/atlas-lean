/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.HierarchicalDiagonalCollapse
import CSLibExt.Computability.Automata.Register.NestedEqualityComplexity

/-!
# Tests for closed-form/singly-exponential bounds, diagonal determinization, and chain subsupports

Unit tests exercising `splitSupportBound_eq_sum`, `nestedDetRegisterBound_le_singlyExp`,
`nestedUniversalBoundNum_le_singlyExp`, `nestedDetStateBound_le_doublyExp`,
`exists_singlyExp_dra_nestedEq`, `DclSystem.hasSubsupports_of_chainLeaf`,
`hasSubsupports_hierEqStructure_of_dcl`, and `nra_and_coNra_imp_dra_hierEq_diagonal`.
-/

namespace Cslib.Automata.Register.NestedEqualityImprovementsTests

open Cslib.Nominal Cslib.Language Cslib.Automata.Register

/-- Closed-form sum `splitSupportBound 3 2 1 = 1 * (2 + 8 + 64) = 74`. -/
example : splitSupportBound 3 2 1 = 74 ∧
    (1 * ∑ j ∈ Finset.range 3, 2 ^ (j + 1) * ((1 + 1) ^ 1) ^ (j * (j + 1) / 2)) = 74 := by
  decide

/-- Singly exponential register and URA width bounds and doubly exponential state bound. -/
example (q₁ r₁ q₂ r₂ : ℕ) :
    nestedDetRegisterBound q₁ r₁ q₂ r₂ ≤
      2 ^ nestedRegExponent (pairDimension q₁ r₁ q₂ r₂) ∧
    nestedUniversalBoundNum q₁ r₁ ≤ 2 ^ nestedWidthExponent (q₁ + r₁ + 1) ∧
    nestedDetStateBound q₁ r₁ q₂ r₂ ≤
      2 ^ (2 ^ nestedStateExponent (pairDimension q₁ r₁ q₂ r₂)) :=
  ⟨nestedDetRegisterBound_le_singlyExp q₁ r₁ q₂ r₂,
   nestedUniversalBoundNum_le_singlyExp q₁ r₁,
   nestedDetStateBound_le_doublyExp q₁ r₁ q₂ r₂⟩

/-- Short diagonal-subgroup determinization proof, chain-leaf geometric subsupports, and vector-space
failure of bounded real subsupports. -/
example (L : Language (Bool × HierAtom ℕ 3))
    (hL : IsNRARecognizable (hierEqStructure ℕ 3) L)
    (hLc : IsNRARecognizable (hierEqStructure ℕ 3) Lᶜ) :
    HasSubsupports (RelAut (hierEqStructure ℕ 3)) (HierAtom ℕ 3) ∧
      (IsDRARecognizable (hierEqStructure ℕ 3) L ∧
        IsDRARecognizable (hierEqStructure ℕ 3) Lᶜ) ∧
      ¬ HasBoundedSubsupports (RelAut vecF2Structure) (ℕ →₀ ZMod 2) :=
  ⟨hasSubsupports_hierEqStructure_of_dcl ℕ 3,
   nra_and_coNra_imp_dra_hierEq_diagonal hL hLc,
   not_hasBoundedSubsupports_vecF2Structure⟩

/-- Regression check matching printed expanded polynomials against `nested*Exponent` definitions. -/
example (n : ℕ) :
    let R := 4 * n * (2 * n + 2 * n ^ 2 + 8 * n ^ 3)
    nestedRegExponent n = R ∧
      nestedWidthExponent n = 3 + 6 * n + 2 * n ^ 2 + (4 * n + 2) * R ∧
      nestedStateExponent n = 8 + 5 * n + 2 * n ^ 2 + (4 * n + 4) * R :=
  ⟨nestedRegExponent_eq n,
   by rw [← nestedRegExponent_eq n]; exact nestedWidthExponent_eq n,
   by rw [← nestedRegExponent_eq n]; exact nestedStateExponent_eq n⟩

end Cslib.Automata.Register.NestedEqualityImprovementsTests
