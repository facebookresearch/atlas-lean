/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.CommutingWords

/-!
# Commuting words: boundary tests

Both directions of `append_comm_iff_exists_flatten_replicate` on concrete words, the cases of
the empty word, two letters that do not commute, and the consequences for primitive words and
letters. The letters `a` and `b` are written `0` and `1`.
-/

namespace CommutingWordsTests

open Cslib.AutomatedReasoning.StringConstraints MetaMathlibExt

/-- `abab` and `ab` are powers of `ab`, so they commute. -/
example : [0, 1, 0, 1] ++ [0, 1] = [0, 1] ++ [0, 1, 0, 1] :=
  append_comm_iff_exists_flatten_replicate.mpr ⟨[0, 1], 2, 1, rfl, rfl⟩

/-- `aa` and `aaa` commute, so they are powers of one word. -/
example : ∃ (w : List ℕ) (p q : ℕ),
    [0, 0] = (List.replicate p w).flatten ∧ [0, 0, 0] = (List.replicate q w).flatten :=
  append_comm_iff_exists_flatten_replicate.mp rfl

/-- The empty word and any word `v` commute, so both are powers of one word. -/
example (v : List ℕ) : ∃ (w : List ℕ) (p q : ℕ),
    [] = (List.replicate p w).flatten ∧ v = (List.replicate q w).flatten :=
  append_comm_iff_exists_flatten_replicate.mp (by simp)

/-- The root may be empty, with any exponents. -/
example : ([] : List ℕ) ++ [] = [] ++ [] :=
  append_comm_iff_exists_flatten_replicate.mpr ⟨[], 3, 5, by simp, by simp⟩

/-- Two distinct letters do not commute, so they are not powers of one word. -/
example : ¬ ∃ (w : List ℕ) (p q : ℕ),
    [0] = (List.replicate p w).flatten ∧ [1] = (List.replicate q w).flatten := by
  rw [← append_comm_iff_exists_flatten_replicate]
  decide

/-- A word that commutes with the primitive word `ab` is a power of `ab`. -/
example {v : List ℕ} (h : [0, 1] ++ v = v ++ [0, 1]) :
    ∃ q, v = (List.replicate q [0, 1]).flatten :=
  exists_eq_flatten_replicate_of_isPrimitiveWord_of_append_comm
    (isPrimitiveWord_replicate_append_singleton (a := 0) (b := 1) (by decide) 1) h

/-- A word that commutes with a letter is a power of that letter. -/
example {v : List ℕ} (h : [0] ++ v = v ++ [0]) : ∃ n, v = List.replicate n 0 :=
  exists_eq_replicate_of_append_comm_singleton h

/-- `aab` is primitive. -/
example : IsPrimitiveWord [0, 0, 1] :=
  isPrimitiveWord_replicate_append_singleton (a := 0) (b := 1) (by decide) 2

/-- `abab` is not primitive: it is the square of `ab`. -/
example : ¬ IsPrimitiveWord [0, 1, 0, 1] := fun h =>
  absurd (h.2 [0, 1] 2 rfl) (by decide)

end CommutingWordsTests
