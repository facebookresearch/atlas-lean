/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.NeuralCode

@[expose] public section

namespace MathlibExt.Combinatorics.NeuralCodeWanted

/-- Every neural code on `n` neurons has a finite listing of its codewords and an open
realization in some Euclidean dimension. A code is an arbitrary `Set (Finset (Fin n))`,
with no downward-closure or nonemptiness condition. Its maximal codewords are exactly
its members with no strictly larger member.

The stimulus space `X` is open in the ambient Euclidean space, and each `U i` is open
in `X`. `NeuralCode.Realizes C X U` states that membership of a word is equivalent to
nonemptiness of its intersection-minus-union region. Since `U i : Set X`, the empty
intersection is all of `X`. In particular, the empty word occurs exactly when some
stimulus belongs to none of the `U i`. The code and stimulus space may be empty.

Source: Aaron Chen, Florian Frick and Anne Shiu, *Neural codes, decidability, and a new
local obstruction to convexity*, SIAM Journal on Applied Algebra and Geometry 3 (2019),
no. 1, 44–66, https://doi.org/10.1137/18M1186563; arXiv:1803.11516v2,
Definition 2.1, Remark 2.5, and the remarks after Remark 2.2. -/
public theorem_wanted exists_listed_open_realization (n : ℕ) (C : NeuralCode n) :
    ∃ (d : ℕ) (words : Finset (Finset (Fin n)))
      (X : Set (EuclideanSpace ℝ (Fin d))) (U : Fin n → Set X),
      (∀ σ, σ ∈ words ↔ σ ∈ C) ∧
      (∀ σ, Maximal (· ∈ C) σ ↔
        σ ∈ C ∧ ∀ τ ∈ C, σ ⊆ τ → τ = σ) ∧
      IsOpen X ∧ (∀ i, IsOpen (U i)) ∧ NeuralCode.Realizes C X U ∧
      ((∅ : Finset (Fin n)) ∈ C ↔ ∃ x : X, ∀ i, x ∉ U i)

end MathlibExt.Combinatorics.NeuralCodeWanted
