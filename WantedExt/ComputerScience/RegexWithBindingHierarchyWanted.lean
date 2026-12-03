/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Databases.RegexWithBinding
public import Mathlib.Basic.Countable.Basic

/-!
# Strictness of the data-language hierarchy for iterated binding

M. Praveen and B. Srivathsan, *Nesting Depth of Operators in Graph Database Queries:
Expressiveness vs. Evaluation Complexity*, ICALP 2016, doi:10.4230/LIPIcs.ICALP.2016.117.
Theorem 3.3, pp. 5–6 of <https://arxiv.org/abs/1603.00658v2>, for the witnesses of
Definition 3.1. The proof uses the mismatch lemma (Lemma 3.2 and Appendix A.2).
-/

namespace Cslib.Databases.REWB

/-- **Strict language separation for iterated bindings.** For `i = k+1`, take `i` distinct
opening and `i` distinct closing letters, all distinct from one another. The witness rᵢ is
in Fᵢ, but no Eᵢ expression denotes its data language, even allowing arbitrary additional
variable names and compatible initial valuations. Hence no Fᵢ₋₁ expression does either.
Only the first `i` values from each sequence are used or required to be distinct. -/
public theorem_wanted witness_language_separation {α D : Type*} [Finite α] [Countable D]
    [Infinite D] (a b : ℕ → α) (k : ℕ)
    (hdistinct : Function.Injective (fun p : Bool × Fin (k + 1) =>
      if p.1 then a p.2.val else b p.2.val)) :
    ¬ ∃ r : Expr α, InLevel (.e k) r ∧ r.language D = (witness a b k).language D

end Cslib.Databases.REWB
