/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic

@[expose] public section

/-!
# Tests for `ContainsMonoAPofLength`

Tests of the rest of `MathlibExt.Combinatorics.AP.Basic` are in
`MathlibExtTest.Combinatorics.AP.BasicTests`.
-/

namespace MathlibExtTest.Combinatorics.AP.Basic

-- With an empty colour type there is no colour, so no colouring contains a monochromatic
-- progression, not even one of length `0`.
example (M : Set ℕ) (coloring : M → Empty) : ¬ ContainsMonoAPofLength coloring 0 := by
  rintro ⟨c, -⟩
  exact c.elim

example (M : Set ℕ) (coloring : M → Fin 0) (k : ℕ) : ¬ ContainsMonoAPofLength coloring k := by
  rintro ⟨c, -⟩
  exact c.elim0

-- With a colour available, the empty progression witnesses length `0`.
example (M : Set ℕ) (coloring : M → Fin 2) : ContainsMonoAPofLength coloring 0 :=
  ⟨0, ∅, by simp, by simp⟩

-- A single element is a monochromatic progression of length `1`.
example (coloring : (Set.Icc 1 3 : Set ℕ) → Fin 2) : ContainsMonoAPofLength coloring 1 := by
  let x : (Set.Icc 1 3 : Set ℕ) := ⟨2, by simp⟩
  exact ⟨coloring x, {x}, by simp, by simp⟩

end MathlibExtTest.Combinatorics.AP.Basic
