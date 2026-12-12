/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.GolayCode

open MathlibExt.Combinatorics.Coding.GolayCode

-- The first row of the generator matrix, `g(x)` followed by its parity bit, is a codeword.
example : generatorMatrix 0 ∈ golayCode :=
  Submodule.subset_span ⟨0, rfl⟩

-- That codeword has weight `8`, the minimum distance.
example : hammingNorm (generatorMatrix 0) = 8 := by
  decide

-- The code has dimension `12`, `2 ^ 12` codewords, and contains the all-ones word.
example : Module.finrank (ZMod 2) golayCode = 12 :=
  finrank_golayCode

example : Nat.card golayCode = 2 ^ 12 :=
  card_golayCode

example : (1 : Fin 24 → ZMod 2) ∈ golayCode :=
  one_mem_golayCode

-- No codeword has weight `4`, although `4` divides every weight.
example {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) (h : hammingNorm c = 4) : c = 0 := by
  by_contra h0
  have := eight_le_hammingNorm hc h0
  omega

-- The sum of the first two rows is a codeword of weight `8`.
example : generatorMatrix 0 + generatorMatrix 1 ∈ golayCode :=
  add_mem (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)

example : hammingNorm (generatorMatrix 0 + generatorMatrix 1) = 8 := by
  decide

-- Every codeword is a combination of the twelve rows, which are linearly independent.
example {c : Fin 24 → ZMod 2} (hc : c ∈ golayCode) :
    ∃ a : Fin 12 → ZMod 2, ∑ j, a j • generatorMatrix j = c :=
  mem_golayCode_iff.1 hc

example : LinearIndependent (ZMod 2) fun j => generatorMatrix j :=
  linearIndependent_generatorMatrix
