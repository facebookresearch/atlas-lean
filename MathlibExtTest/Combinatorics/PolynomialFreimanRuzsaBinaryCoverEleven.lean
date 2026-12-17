/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryCoverEleven

/-! # Checks for the exponent-eleven binary coset cover -/

namespace MathlibExtTest.Combinatorics.PolynomialFreimanRuzsaBinaryCoverEleven

open MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
open scoped Pointwise

-- With `ε = 1`, every large enough `K` allows a cover by `K ^ 12` translates.
example : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
    ∀ (n : ℕ) (A : Finset (BinaryAmbientSpace n)), A.Nonempty →
      ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        ∃ H : Submodule (ZMod 2) (BinaryAmbientSpace n), Nat.card H ≤ A.card ∧
          CovByVAdd (BinaryAmbientSpace n) (Real.rpow K (11 + 1))
            (A : Set (BinaryAmbientSpace n)) (H : Set (BinaryAmbientSpace n)) :=
  liao2024SimplifiedUpperBound11_holds 1 one_pos

-- The ported covering theorem applies directly in `𝔽₂ⁿ`, with fewer than `2 K ^ 11` cosets.
example (n : ℕ) (A : Set (Fin n → ZMod 2)) (K : ℝ) (hA₀ : A.Nonempty) (hA : A.Finite)
    (hK : Nat.card ↥(A + A) ≤ K * A.ncard) :
    ∃ (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (c : Set (Fin n → ZMod 2)),
      c.Finite ∧ (H : Set (Fin n → ZMod 2)).Finite ∧ Nat.card c < 2 * K ^ (11 : ℝ) ∧
        (H : Set (Fin n → ZMod 2)).ncard ≤ A.ncard ∧ A ⊆ c + H :=
  PFR_conjecture_improv hA₀ hA hK

end MathlibExtTest.Combinatorics.PolynomialFreimanRuzsaBinaryCoverEleven
