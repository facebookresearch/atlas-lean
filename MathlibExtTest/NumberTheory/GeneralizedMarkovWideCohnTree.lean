/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedMarkovTreeComputation
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

/-! # Tests for the correspondence of the wide Cohn and Markov trees -/

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovWideCohnTree

open MetaMathlibExt

-- Use the root classification, not the theorem that associates the two trees.
private theorem classical_wide_root :
    let T := wideGenCohnTree 0 (-1) []
    IsGenCohnTriple 0 T.1 T.2.1 T.2.2 1 1 1 := by
  dsimp only
  rw [wideGenCohnTree_nil]
  exact (isGenCohnTriple_one_iff 0).1 (-1)

-- Compute both Cohn children from the Cohn step and independently compute the two Vieta jumps.
private theorem classical_wide_child (d : Bool) :
    let T := wideGenCohnTree 0 (-1) [d]
    IsGenCohnTriple 0 T.1 T.2.1 T.2.2 1 2 1 := by
  dsimp only
  rw [show [d] = [] ++ [d] by rfl, wideGenCohnTree_append_singleton, wideGenCohnTree_nil]
  have h := ((isGenCohnTriple_one_iff 0).1 (-1)).step
  cases d with
  | false => rw [genCohnStep_false]; exact h.1
  | true => rw [genCohnStep_true]; exact h.2

example (d : Bool) : genMarkovVieta 0 d (1, 1, 1) = (1, 2, 1) := by
  cases d with
  | false =>
    rw [genMarkovVieta_false]
    decide
  | true =>
    rw [genMarkovVieta_true]
    decide

-- The two concrete witnesses exercise a tied middle entry and a strict maximum.
example : (∃ P Q R, IsGenCohnTriple 0 P Q R 1 1 1) ∧
    ∃ P Q R, IsGenCohnTriple 0 P Q R 1 2 1 :=
  ⟨⟨_, _, _, classical_wide_root⟩, ⟨_, _, _, classical_wide_child true⟩⟩

example :
    (let T := wideGenCohnTree 0 (-1) [false]
     let U := wideGenMarkovTree 0 [false]
     IsGenCohnTriple 0 T.1 T.2.1 T.2.2 U.1 U.2.1 U.2.2) ∧
    ∃ P Q R, IsGenCohnTriple 0 P Q R 1 2 1 := by
  have h : IsGenMarkovTriple 0 1 2 1 := by
    rw [isGenMarkovTriple_iff]
    decide
  obtain ⟨hvertices, hexists⟩ := wideGenCohnTree_isGenCohnTriple 0 (-1)
  exact ⟨hvertices [false], hexists 1 2 1 h (by decide) (by decide)⟩

end MathlibExtTest.NumberTheory.GeneralizedMarkovWideCohnTree
