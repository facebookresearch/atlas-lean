/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.IdentityProductNecklaceComplete
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.Enumerative.IdentityProductNecklaceComplete

open MetaMathlibExt

-- Positive checks at small concrete parameters.

example :
    Set.ncard {x : Fin 2 → Unit | (List.ofFn x).prod = 1 ∧ x ∘ ⇑((finRotate 2) ^ 2) = x} =
      ∑ d ∈ (2 : ℕ).divisors, Set.ncard {x : Fin 2 → Unit | (List.ofFn x).prod = 1 ∧
        x ∘ ⇑((finRotate 2) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate 2) ^ l) ≠ x} :=
  card_identityProduct_period_eq_sum_smallestPeriod Unit 2 2 (by omega)

example :
    (Set.ncard {O : Set (Fin 2 → Unit) | ∃ x, (List.ofFn x).prod ∈ ({()} : Set Unit) ∧
        O = tupleRotationOrbit x} : ℚ) =
      (1 / 2 : ℚ) * ∑ d ∈ (2 : ℕ).divisors, (Nat.totient (2 / d) : ℚ) *
        (Set.ncard {a : Unit | a ^ (2 / d) ∈ ({()} : Set Unit)} : ℚ) *
        (Fintype.card Unit : ℚ) ^ (d - 1) :=
  productInNecklace_count Unit {()} (fun _ _ _ => rfl) 2 (by omega)

example (F : Type*) [Field F] [Fintype F] :
    Set.ncard {O : Set F | ∃ z, Algebra.trace F F z = 0 ∧
        O = Set.range (fun σ : F ≃ₐ[F] F => σ z) ∧ O.ncard = 1} =
      Set.ncard {O : Set (Fin 1 → F) | ∃ a, ∑ i, a i = 0 ∧ O = tupleRotationOrbit a ∧
        O.ncard = 1} :=
  card_traceZero_conjClasses_size_eq F F 1 (Module.finrank_self F)

example (F : Type*) [Field F] [Fintype F] :
    Set.ncard {p : Polynomial F | p.Monic ∧ Irreducible p ∧ p.natDegree = 2 ∧
        p.coeff (2 - 1) = 0} =
      Set.ncard {O : Set (Fin 2 → F) | ∃ a, ∑ i, a i = 0 ∧ O = tupleRotationOrbit a ∧
        O.ncard = 2} :=
  card_monic_irreducible_nextCoeff_zero F 2 (by omega)

-- Negative check: `card_identityProduct_period_eq_sum_smallestPeriod` requires `0 < k`
-- (at `k = 0`, `0.divisors = ∅` so the RHS is `0`, while the LHS is `1` for `Unit`).
example :
    Set.ncard {x : Fin 1 → Unit | (List.ofFn x).prod = 1 ∧ x ∘ ⇑((finRotate 1) ^ 0) = x} ≠
      ∑ d ∈ (0 : ℕ).divisors, Set.ncard {x : Fin 1 → Unit | (List.ofFn x).prod = 1 ∧
        x ∘ ⇑((finRotate 1) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate 1) ^ l) ≠ x} := by
  have h1 : {x : Fin 1 → Unit | (List.ofFn x).prod = 1 ∧ x ∘ ⇑((finRotate 1) ^ 0) = x} =
      {fun _ => ()} := by
    ext x
    simp [Subsingleton.elim x (fun _ => ())]
  rw [h1, Set.ncard_singleton]
  simp

end MathlibExtTest.Combinatorics.Enumerative.IdentityProductNecklaceComplete
