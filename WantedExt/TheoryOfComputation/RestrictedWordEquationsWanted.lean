/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationsWithLength.RestrictedWordEquations

/-! # Characterizations of restricted classes of word equations -/

@[expose] public section

namespace Cslib.RestrictedWordEquationsWanted

open Cslib.AutomatedReasoning.StringConstraints
open WordEq
open scoped List

/-- The occurrence and order characterizations of quadratic, regular,
regular-ordered, strictly regular-ordered, non-cross, and one-variable word
equations. Constants are removed by `sideVariables`; shared-variable projections
retain their order and omit variables present on only one side. Regular equations
are quadratic. Non-cross is checked on each side separately, and one-variable
means at most one distinct variable, with arbitrary repetitions.

Empty sides and ground equations are included, following Day and Manea,
"On the structure of solution-sets to regular word equations", Theory of
Computing Systems 68 (2024), Section 2,
https://doi.org/10.1007/s00224-021-10058-5, and Day, Ganesh, He, Manea, and Nowotka,
"The Satisfiability of Word Equations: Decidable and Undecidable Theories",
RP 2018, Section 2, https://doi.org/10.1007/978-3-030-00250-3_2.
The occurrence and non-cross restrictions also follow Day, Manea, and Nowotka,
"The Hardness of Solving Simple Word Equations", MFCS 2017, Section 2,
https://doi.org/10.4230/LIPIcs.MFCS.2017.18; that source requires nonempty sides,
whereas the characterizations here use the empty-word convention above. -/
public theorem_wanted restrictedWordEquations_iff {A X : Type*} [DecidableEq X]
    (e : WordEq A X) :
    (e.IsQuadratic ↔ ∀ x : X,
      (sideVariables e.lhs).count x + (sideVariables e.rhs).count x ≤ 2) ∧
    (e.IsRegular ↔ ∀ x : X,
      (sideVariables e.lhs).count x ≤ 1 ∧ (sideVariables e.rhs).count x ≤ 1) ∧
    (e.IsRegular → e.IsQuadratic) ∧
    (e.IsRegularOrdered ↔ e.IsRegular ∧ ∀ x y : X,
      [x, y] <+ sideVariables e.lhs → ¬ [y, x] <+ sideVariables e.rhs) ∧
    (e.IsRegularOrdered ↔ e.IsRegular ∧
      e.sharedVariableProjection =
        (⟨e.rhs, e.lhs⟩ : WordEq A X).sharedVariableProjection) ∧
    (e.IsStrictlyRegularOrdered ↔ e.IsRegularOrdered ∧ ∀ x : X,
      x ∈ sideVariables e.lhs ↔ x ∈ sideVariables e.rhs) ∧
    (e.IsNonCross ↔
      (∀ x y : X, [x, y, x] <+ sideVariables e.lhs → x = y) ∧
      (∀ x y : X, [x, y, x] <+ sideVariables e.rhs → x = y)) ∧
    (e.IsOneVariable ↔ ∀ x y : X,
      (Sum.inr x ∈ e.lhs ∨ Sum.inr x ∈ e.rhs) →
      (Sum.inr y ∈ e.lhs ∨ Sum.inr y ∈ e.rhs) → x = y)

end Cslib.RestrictedWordEquationsWanted
