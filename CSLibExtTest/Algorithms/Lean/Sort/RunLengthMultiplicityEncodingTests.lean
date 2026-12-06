/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Sort.RunLengthMultiplicityEncoding
meta import CSLibExt.Algorithms.Lean.Sort.RunLengthMultiplicityEncoding

namespace Cslib.Algorithms.Lean.TimeM

-- Execute the encoder against hand-computed outputs without either correctness theorem.
#guard runLengthMultiplicityEncoding [] == []
#guard runLengthMultiplicityEncoding [0, 0] == [(0, 2)]
#guard runLengthMultiplicityEncoding [8, 3, 0, 8, 1, 3, 0, 8] ==
  [(0, 2), (1, 1), (3, 2), (8, 3)]

-- Check the hand-written pairs and their expansion independently of the encoder.
example :
    let pairs : List (Nat × Nat) := [(0, 2), (1, 1), (3, 2), (8, 3)]
    let expanded := pairs.flatMap (fun p => List.replicate p.2 p.1)
    pairs.Pairwise (fun p q => p.1 < q.1) ∧ (∀ p ∈ pairs, 0 < p.2) ∧
      expanded = [0, 0, 1, 3, 3, 8, 8, 8] ∧ expanded.Pairwise (· ≤ ·) ∧
      expanded.Perm [8, 3, 0, 8, 1, 3, 0, 8] := by
  decide

example :
    let xs : List Nat := [8, 3, 0, 8, 1, 3, 0, 8]
    xs.count 0 = 2 ∧ xs.count 1 = 1 ∧ xs.count 3 = 2 ∧ xs.count 8 = 3 ∧ 2 ∉ xs := by
  decide

-- The same expansion can hide duplicate keys or zero counts; neither list is valid.
example :
    let pairs : List (Nat × Nat) := [(4, 1), (4, 2)]
    pairs.flatMap (fun p => List.replicate p.2 p.1) = [4, 4, 4] ∧
      ¬pairs.Pairwise (fun p q => p.1 < q.1) := by
  decide

example :
    let pairs : List (Nat × Nat) := [(0, 0), (4, 3)]
    pairs.flatMap (fun p => List.replicate p.2 p.1) = [4, 4, 4] ∧
      ¬(∀ p ∈ pairs, 0 < p.2) := by
  decide

example : runLengthMultiplicityEncoding [] = [] :=
  (runLengthMultiplicityEncoding_eq_iff _ _).2 (by decide)

example : runLengthMultiplicityEncoding [4, 4, 4] = [(4, 3)] :=
  (runLengthMultiplicityEncoding_eq_iff _ _).2 (by decide)

-- With only zero keys the common binary width is zero, but the run is retained.
example : runLengthMultiplicityEncoding [0, 0] = [(0, 2)] :=
  (runLengthMultiplicityEncoding_eq_iff _ _).2 (by decide)

example : runLengthMultiplicityEncoding [8, 3, 0, 8, 1, 3, 0, 8] =
    [(0, 2), (1, 1), (3, 2), (8, 3)] :=
  (runLengthMultiplicityEncoding_eq_iff _ _).2 (by decide)

example : runLengthMultiplicityEncoding [4, 4, 4] ≠ [(4, 1), (4, 2)] := by
  intro h
  exact (by decide : ¬([(4, 1), (4, 2)] : List (Nat × Nat)).Pairwise (fun p q => p.1 < q.1))
    ((runLengthMultiplicityEncoding_eq_iff _ _).1 h).1

example : runLengthMultiplicityEncoding [4, 4, 4] ≠ [(0, 0), (4, 3)] := by
  intro h
  have hpos := ((runLengthMultiplicityEncoding_eq_iff _ _).1 h).2.1
  exact (by decide : ¬0 < (0 : Nat)) (hpos (0, 0) (by decide))

-- Client use of the key/count API, including an absent key.
example : (8, 3) ∈ runLengthMultiplicityEncoding [8, 3, 0, 8, 1, 3, 0, 8] :=
  (mem_runLengthMultiplicityEncoding_iff _ _ _).2 (by decide)

example : (2, 0) ∉ runLengthMultiplicityEncoding [8, 3, 0, 8, 1, 3, 0, 8] := by
  rw [mem_runLengthMultiplicityEncoding_iff]
  decide

-- A present key with the wrong positive count is still rejected.
example : (8, 2) ∉ runLengthMultiplicityEncoding [8, 3, 0, 8, 1, 3, 0, 8] := by
  rw [mem_runLengthMultiplicityEncoding_iff]
  decide

end Cslib.Algorithms.Lean.TimeM
