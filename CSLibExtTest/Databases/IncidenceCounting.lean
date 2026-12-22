/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.IncidenceCounting
import Mathlib.Tactic.NormNum

/-! # Cloned incidence counts: loops, repeated edges and isolated vertices -/

open Cslib.Databases.PositivePartitionedCNF

namespace IncidenceCountingTests

-- Empty edge list, two isolated vertices. The modulus must exceed four.
example (u v : Fin 0 → Fin 2) :
    countEncoded (encode (clonedIncidence u v 3)) % 8 = 4 := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, countEncoded_incidence_mod u v 3 (by decide)]
  simp

-- A loop forbids choosing its endpoint. The other vertex is unrestricted.
example : countEncoded (encode (clonedIncidence (n := 2) (m := 1)
    (fun _ => 0) (fun _ => 0) 3)) % 8 = 2 := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, countEncoded_incidence_mod _ _ 3 (by decide)]
  decide

-- Doubling the same edge changes the high digits but not the independent-set count.
example : count (clonedIncidence (n := 2) (m := 2) (fun _ => 0) (fun _ => 1) 3) = 67 := by
  rw [count_clonedIncidence]
  decide

example : countEncoded (encode (clonedIncidence (n := 2) (m := 2)
    (fun _ => 0) (fun _ => 1) 3)) % 8 = 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by decide, countEncoded_incidence_mod _ _ 3 (by decide)]
  decide

-- Taking only n copies can lose the count of an edgeless graph.
example (u v : Fin 0 → Fin 2) : countEncoded (encode (clonedIncidence u v 2)) % 4 = 0 := by
  rw [countEncoded_encode, count_clonedIncidence]
  norm_num [Fintype.card_fun]

end IncidenceCountingTests
