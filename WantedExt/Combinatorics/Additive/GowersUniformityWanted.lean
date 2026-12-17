/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval

/-!
# Gowers uniformity norms: wanted theorems

Gowers's quantitative bound for Szemerédi's theorem.

Sources (numbering as indicated):

* [G01] W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11 (2001)
  465–588; numbering of the author's preprint `sz898.dvi`,
  https://www.dpmms.cam.ac.uk/~wtg10/papers.html (journal numbering not checked).
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.Additive.GowersUniformityWanted

/-- **Gowers's bound for Szemerédi's theorem.** Let `0 < δ ≤ 1/2`, let `k` be a positive integer
and let `N ≥ 2^(2^((1/δ)^(2^(2^(k+9)))))`. Then every subset of `{1, …, N}` of size at least
`δN` contains an arithmetic progression of length `k`: Theorem 18.6 of Gowers [G01], whose
bound `2 ↑ 2 ↑ δ⁻¹ ↑ 2 ↑ 2 ↑ (k + 9)` is right-associated. Progressions have nonzero common
difference here; Gowers's Corollary 3.6 counts exactly such "genuine" progressions. The
qualitative statement is `MathlibExt.Combinatorics.Additive.SzemerediWanted.szemeredi`. -/
theorem_wanted szemeredi_gowers_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (k : ℕ)
    (hk : 0 < k) (N : ℕ)
    (hN : (2 : ℝ) ^ ((2 : ℝ) ^ (δ⁻¹ ^ (2 ^ (2 ^ (k + 9)) : ℕ))) ≤ N)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hdens : δ * N ≤ A.card) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A

end MathlibExt.Combinatorics.Additive.GowersUniformityWanted
