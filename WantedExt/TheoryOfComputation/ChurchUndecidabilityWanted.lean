/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Church's theorem: first-order validity is undecidable
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.GodelNumbering
public import CSLibExt.Logics.FirstOrder.Arithmetic
public import Mathlib.Computability.RE

@[expose] public section

namespace Cslib.Logic.ChurchWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

/-- Church's theorem: validity of first-order sentences in the language of arithmetic is
undecidable. The set of Gödel codes of valid sentences is not computable: there is no
computable predicate on `ℕ` that holds exactly on the codes of sentences true in every
structure. The statement is a `ComputablePred` over `ℕ` via the explicit Gödel numbering
`codeSentence`: a bare `¬ ∃ dec : Sentence → Bool` would be false, since classical
choice supplies a characteristic function for every predicate. Validity is quantified
over structures in `Type` only; this is no restriction, since a sentence failing in some
model fails in a countable model by downward Löwenheim–Skolem.
Source: A. Church, "A Note on the Entscheidungsproblem", Journal of Symbolic Logic 1
(1936), 40-41; see also H. Enderton, A Mathematical Introduction to Logic, 2nd ed.,
Academic Press, 2001, §3.5, and M. Sipser, Introduction to the Theory of Computation,
3rd ed., Cengage, 2013, §6.3 (the Entscheidungsproblem). -/
public theorem_wanted church_fol_validity_undecidable :
    ¬ ComputablePred (fun n : ℕ => ∃ φ : ArithmeticLanguage.Sentence,
      codeSentence φ = n ∧ ∀ (M : Type) [ArithmeticLanguage.Structure M], (M ⊨ φ))

end Cslib.Logic.ChurchWanted
