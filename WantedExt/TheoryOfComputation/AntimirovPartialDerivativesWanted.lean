/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.AntimirovPartialDerivatives

/-!
# Antimirov partial derivatives

The imported module provides `RegularExpression.pder` and its recursive equations.
The statement below records its left-quotient property, finiteness of reachable
sets, and recognition of the original language.
-/

@[expose] public section

namespace RegularExpression.AntimirovPartialDerivativesWanted

/-- The union of the languages of the partial derivatives of `r` with respect to
a letter `a` is the left quotient `{w | a :: w ∈ r.matches'}`. Starting from `{r}`
and applying partial derivatives elementwise along words reaches only finitely
many sets. A word belongs to `r.matches'` exactly when some expression in its
reached set matches the empty word, giving recognition by the partial-derivative
automaton and its subset construction.
The alphabet needs decidable equality, but need not be finite.

Source: T. Nipkow and D. Traytel, "Unified decision procedures for regular expression
equivalence", Interactive Theorem Proving (ITP 2014), Lecture Notes in Computer Science
8558, Springer, 2014, Section 4.2 (the characteristic property and interpretation P),
crediting V. Antimirov, "Partial derivatives of regular expressions and finite automaton
constructions", Theoretical Computer Science 155 (1996). -/
public theorem_wanted pder_correct_and_finite_wanted {α : Type*} [DecidableEq α]
    (r : RegularExpression α) :
    (∀ a : α, (⨆ s ∈ r.pder a, s.matches') = {w | a :: w ∈ r.matches'}) ∧
      Set.Finite (Set.range fun w : List α =>
        w.foldl (fun R a => R.biUnion (·.pder a)) ({r} : Finset (RegularExpression α))) ∧
      (∀ w : List α, w ∈ r.matches' ↔
        ∃ s ∈ w.foldl (fun R a => R.biUnion (·.pder a))
          ({r} : Finset (RegularExpression α)), s.matchEpsilon)

end RegularExpression.AntimirovPartialDerivativesWanted
