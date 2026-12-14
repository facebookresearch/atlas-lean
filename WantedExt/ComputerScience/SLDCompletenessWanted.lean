/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logic.SLDSemantics

/-! # The lifting step of SLD completeness -/

@[expose] public section

namespace Cslib.LogicProgramming.SLD

open FirstOrder

/-- **Lifting implication trees for SLD refutations.** If every atom in the instance of a
query has a term implication tree, then for every selection rule there is a successful,
standardized-apart SLD derivation of the original query with a computed answer at least as
general as the instantiating substitution on the query's variables. The tree assumption
implies correctness of the answer, and a finite query has finitely many trees to lift.

Source: [Strass, *Correctness of SLD Resolution* (Lecture 4, Lemma 4.15,
slides 28–29)][strass2026sldcorrectness]. This is the remaining operational step in
Theorem 4.13; the semantic reduction and the ground consequence of Theorem 4.37 do not
assume it as an axiom. -/
theorem_wanted sld_liftsImplicationTrees {L : Language} (P : Set (Clause L)) :
    LiftsImplicationTrees P

end Cslib.LogicProgramming.SLD
