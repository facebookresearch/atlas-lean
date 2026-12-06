/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Words.PrimitiveWord

@[expose] public section

namespace MetaMathlibExt.PrimitiveRootWanted

/-- Every nonempty finite word is a positive power of a primitive word, its primitive root.
If positive powers of two primitive words agree, both the words and the exponents agree.
The power of a word is the concatenation of the specified number of copies of that word.

Sources: Aleksi Saarela, "Systems of word equations, polynomials and linear algebra:
A new approach", European Journal of Combinatorics 47 (2015), 1–14,
arXiv:1401.7498v1, Theorem 2.3 and Lemma 2.2,
<https://doi.org/10.1016/j.ejc.2015.01.005>;
Aleksi Saarela, "Hardness Results for Constant-Free Pattern Languages and Word Equations",
ICALP 2020, LIPIcs 168, Article 140, Theorem 1, item 2,
<https://doi.org/10.4230/LIPIcs.ICALP.2020.140>. -/
public theorem_wanted exists_isPrimitiveWord_and_unique {α : Type*} :
    (∀ (W : List α) (hW : W ≠ []),
      ∃ (R : List α) (k : ℕ),
        IsPrimitiveWord R ∧ 1 ≤ k ∧ List.flatten (List.replicate k R) = W) ∧
    ∀ (R S : List α) (i j : ℕ) (hR : IsPrimitiveWord R) (hS : IsPrimitiveWord S)
      (hi : 1 ≤ i) (hj : 1 ≤ j)
      (hpow : List.flatten (List.replicate i R) = List.flatten (List.replicate j S)),
      R = S ∧ i = j

end MetaMathlibExt.PrimitiveRootWanted
