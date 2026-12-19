/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CommonInvariantSublatticesOfConradsPair

open Matrix MetaMathlibExt

-- Five splits in the Gaussian integers: the printed pair has six common stable
-- sublattices of index twenty-five.
example :
    let A : Matrix (Fin 3) (Fin 3) ℤ := !![7, -10, 5; 4, -5, 3; -1, 3, 0]
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![8, -11, 6; 5, -6, 4; 0, 2, 1]
    Nat.card {L : AddSubgroup (Fin 3 → ℤ) //
      (∀ x ∈ L, A *ᵥ x ∈ L ∧ B *ᵥ x ∈ L) ∧ L.index = 25} = 6 := by
  obtain ⟨_, _, _, _, _, _, counts⟩ :=
    common_invariant_sublattices_of_conrads_commuting_integral_pair
  exact (counts 5 2 (by decide)).trans (by decide)
