/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP

/-! # Tests for one-way functions implying P ≠ NP -/

namespace CSLibExtTest.Complexity.KeyTheorems.OWFImpliesPNeNP

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP

example (f : (n : ℕ) → (Fin n → Bool) → List Bool) (hf : IsOneWayFunction f) : P ≠ NP :=
  owf_implies_p_ne_np f hf

-- If `P = NP`, no family of functions is one-way.
example (h : P = NP) (f : (n : ℕ) → (Fin n → Bool) → List Bool) : ¬ IsOneWayFunction f :=
  fun hf => owf_implies_p_ne_np f hf h

-- One-way permutations imply `P ≠ NP` too, since they are one-way functions.
example (π : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool)) (hπ : IsOneWayPermutation π) :
    P ≠ NP :=
  owf_implies_p_ne_np _ (one_way_permutation_implies_one_way_function hπ)

end CSLibExtTest.Complexity.KeyTheorems.OWFImpliesPNeNP
