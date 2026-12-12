/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ExponentialCandidateKeys
import Mathlib.Data.Fintype.BigOperators

/-! # Exponential candidate-key construction -/

namespace Cslib.Databases.ExponentialCandidateKeysTests

example (n : ℕ) :
    ∃ F : Finset (FD (Fin n × Bool)), F.card = 2 * n ∧
      Nonempty ((Fin n → Bool) ↪ {K : Finset (Fin n × Bool) // IsCandidateKey F K}) :=
  exists_exponential_candidate_keys n

-- Two pairs give four dependencies and at least four distinct candidate keys.
example : ∃ F : Finset (FD (Fin 2 × Bool)), F.card = 4 ∧
    ∃ keys : Finset {K : Finset (Fin 2 × Bool) // IsCandidateKey F K}, keys.card = 4 := by
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_exponential_candidate_keys 2
  refine ⟨F, hF, Finset.univ.map e, ?_⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fun]
  decide

end Cslib.Databases.ExponentialCandidateKeysTests
