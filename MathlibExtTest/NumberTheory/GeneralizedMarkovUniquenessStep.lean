/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessStep

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessStep

open MetaMathlibExt

-- Both children of the `(1, 1, 1)` triple are `(1, 2, 1)` triples.
example :
    let P := genCohnP1 0 0
    let Q := genCohnQ1 0 0
    let R := genCohnR1 0 0
    IsGenCohnTriple 0 P (P * Q - genCohnS 0) Q 1 2 1 ∧
      IsGenCohnTriple 0 Q (Q * R - genCohnS 0) R 1 2 1 :=
  ((isGenCohnTriple_one_iff 0).1 0).step

-- The narrow root is associated with `(1, 2, 1)` without using the same-path theorem.
example :
    let T := genCohnTree 0 (-1) []
    let U := genMarkovTree 0 []
    IsGenCohnTriple 0 T.1 T.2.1 T.2.2 U.1 U.2.1 U.2.2 := by
  dsimp only
  rw [genMarkovTree_nil]
  exact genCohnTree_nil_isGenCohnTriple 0 (-1)

-- The children retain opposite endpoints. Compute the numerical vertices via Vieta jumps
-- and certify their matching matrix vertices independently via the Cohn step lemma.
example (d : Bool) :
    let T := genCohnTree 0 (-1) [d]
    let u : ℕ × ℕ × ℕ := if d then (2, 5, 1) else (1, 5, 2)
    genMarkovTree 0 [d] = u ∧ IsGenCohnTriple 0 T.1 T.2.1 T.2.2 u.1 u.2.1 u.2.2 := by
  have hc : genCohnTree 0 (-1) [d] = genCohnStep 0 d (genCohnTree 0 (-1) []) := by
    rw [genCohnTree_eq_wideGenCohnTree, show false :: [d] = [false] ++ [d] by rfl,
      wideGenCohnTree_append_singleton, ← genCohnTree_eq_wideGenCohnTree 0 (-1) []]
  have h := (genCohnTree_nil_isGenCohnTriple 0 (-1)).step
  dsimp only
  rw [hc, show [d] = [] ++ [d] by rfl, genMarkovTree_append_singleton, genMarkovTree_nil]
  cases d
  · rw [genCohnStep_false, genMarkovVieta_false]
    exact ⟨by decide, h.1⟩
  · rw [genCohnStep_true, genMarkovVieta_true]
    exact ⟨by decide, h.2⟩

-- A client can obtain the correspondence for a path with both directions.
example :
    let T := genCohnTree 1 (-1) [true, false]
    let U := genMarkovTree 1 [true, false]
    IsGenCohnTriple 1 T.1 T.2.1 T.2.2 U.1 U.2.1 U.2.2 :=
  genCohnTree_isGenCohnTriple 1 (-1) [true, false]

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessStep
