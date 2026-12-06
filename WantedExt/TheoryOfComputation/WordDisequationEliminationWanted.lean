/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.WordDisequations

@[expose] public section

namespace Cslib.AutomatedReasoning.StringConstraints.WordDisequationsWanted

open Cslib.Logic.PL

/-- Elimination of word disequations over a finite alphabet, represented by a list
`letters` containing every letter. For each equation with sides `L` and `R`,
`WordEq.disequationFormula` is the positive formula
`(⋁ a, L = R a x ∨ R = L a x) ∨ (⋁ a ≠ b, L = x a y ∧ R = x b z)`,
where the disjunctions range over `letters`. Its three pairwise distinct fresh
variables `x`, `y`, `z` are the `prefix`, `leftTail`, `rightTail` constructors of
`WordEq.DisequationSlot`, disjoint from the original variables in the sum type.
The disequation has a solution exactly when this positive formula has a solution.

Consequently every propositional combination of word equations and disequations
is equisatisfiable with the positive word-equation formula
`WordEquationProposition.toPositive letters p`. Negation is implication to falsity
in `Proposition`; distinct disequations receive independent witness triples in
`WordEquationProposition.ExtendedVars`. Substitutions may assign empty words, and
the alphabet may be empty. Decidable equality is used to enumerate unequal letters.

Source: V. Diekert, "Makanin's Algorithm for Solving Word Equations with Regular
Constraints", Report 1998/02, Universität Stuttgart (1998), §2.4, Proposition 2.8;
with minor modifications, Chapter 12 of M. Lothaire, Algebraic Combinatorics on
Words, Cambridge University Press (2002), pp. 387–442,
https://doi.org/10.1017/CBO9781107326019.013. -/
theorem_wanted word_disequation_elimination {α V : Type*} [DecidableEq α]
    (letters : List α) (complete : ∀ a : α, a ∈ letters) :
    (∀ e : WordEq α V,
      (∃ σ : V → List α, ¬e.Satisfies σ) ↔
        ∃ τ : V ⊕ WordEq.DisequationSlot → List α,
          Sat τ (e.disequationFormula letters)) ∧
    (∀ p : Proposition (WordEq α V),
      (∃ σ : V → List α, WordEquationProposition.Holds σ p) ↔
        ∃ τ : WordEquationProposition.ExtendedVars α V → List α,
          Sat τ (WordEquationProposition.toPositive letters p))

end Cslib.AutomatedReasoning.StringConstraints.WordDisequationsWanted
