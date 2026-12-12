/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.CandidateKeyCount

/-!
# Tests for the number of candidate keys

Statement pins. Over four attributes the uniform key dependencies of size `2` have
`6 = 4.choose 2` candidate keys. A single dependency `{0} → {1}` over two attributes has the
single candidate key `{0}`. For `k = 0` the empty set is the only candidate key. For `k` larger
than the number of attributes there are no dependencies and the only candidate key is the set of
all attributes, so the hypothesis `k ≤ n` is needed.
-/

@[expose] public section

namespace Cslib.Databases.CandidateKeyCountTests

open Cslib.Databases

-- Statement pins.
example {A : Type*} [Fintype A] [DecidableEq A] (F : Finset (FD A)) :
    (candidateKeys F).card ≤ (Fintype.card A).choose (Fintype.card A / 2) :=
  card_candidateKeys_le F

example {A : Type*} [Fintype A] [DecidableEq A] :
    (candidateKeys (uniformKeyFDs (A := A) (Fintype.card A / 2))).card =
      (Fintype.card A).choose (Fintype.card A / 2) :=
  card_candidateKeys_uniformKeyFDs

-- Four attributes, keys of size `2`: six candidate keys.
example : (candidateKeys (uniformKeyFDs (A := Fin 4) 2)).card = 6 := by
  rw [candidateKeys_uniformKeyFDs (by decide), Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  rfl

-- `{0} → {1}` over two attributes: the only candidate key is `{0}`.
example : candidateKeys ({⟨{0}, {1}⟩} : Finset (FD (Fin 2))) = {{0}} := by
  decide

-- `k = 0`: the empty set is the only candidate key.
example : candidateKeys (uniformKeyFDs (A := Fin 3) 0) = {∅} := by
  rw [candidateKeys_uniformKeyFDs (Nat.zero_le _), Finset.powersetCard_zero]

-- `k = 3` over two attributes: no dependencies, so the only candidate key is the set of all
-- attributes, which does not have `3` elements.
example : candidateKeys (uniformKeyFDs (A := Fin 2) 3) = {Finset.univ} := by
  decide

end Cslib.Databases.CandidateKeyCountTests
