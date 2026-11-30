/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Multiset.Count

/-! # Abelian factor complexity of finite words

Two contiguous factors with the same multiplicity of each letter represent the same abelian
factor. We use the multiset of letters to represent its Parikh vector.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.Assembly

/-- The distinct multisets of letters of the contiguous length-`n` factors of a finite word.
Positions and permutations of the same multiset do not count separately. -/
def abelianFactors {α : Type*} [DecidableEq α] (w : List α) (n : ℕ) : Finset (Multiset α) :=
  (DeBruijn.kmers n w).toFinset.image fun v : List α => (v : Multiset α)

/-- The abelian factor complexity of `w` at length `n`: the number of distinct letter
multiplicity vectors of its contiguous length-`n` factors. -/
def abelianFactorComplexity {α : Type*} [DecidableEq α] (w : List α) (n : ℕ) : ℕ :=
  (abelianFactors w n).card

end Cslib.Bioinformatics.Assembly
