/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Computability.BinaryNatEncoding

@[expose] public section

namespace Cslib.Logic.LegacyPL.CNF

/-- The size of a CNF interpreted as a set of clauses, each a set of literals: the sum of
the cardinalities of the distinct literal sets. Reordering or repeating literals or clauses
does not change this size (Atserias–Müller, Section 2). -/
def setSize (F : CNF) : ℕ :=
  (F.map List.toFinset).toFinset.sum Finset.card

/-- **The Atserias–Müller reduction from SAT to resolution proof size.** For every `ε > 0`,
a polynomial-time map from 3-CNF formulas to CNF formulas has the following gap. If `F` is
satisfiable, `G F` has a resolution refutation shorter than `r ^ (1 + ε)`, where
`r = setSize (G F)`. If `F` is unsatisfiable, every resolution refutation of `G F` is longer
than `2 ^ (r ^ (1 / (2 + ε)))`. The latter condition allows a satisfiable output, corresponding
to infinite minimum refutation length. Taking `ε = 1` supplies positive constants `c = 2`
and `d = 3` for the unrefined existence statement.

Here 3-CNF means at most three distinct literals per clause, as in the source. Formulas are
represented by lists, interpreted as sets for size and width; polynomial time uses the
canonical binary encodings of natural numbers, Booleans, products, and lists. The map is
extended to all CNF inputs, with the gap required only on 3-CNF inputs. This declaration
states the existence of a reduction; the concrete relativized refutation encodings are
separate constructions.

Source: A. Atserias and M. Müller, *Automating resolution is NP-hard*, FOCS 2019;
J. ACM 67 (2020), arXiv:1904.02991, Theorem 2, Lemmas 4, 10, and 11, and Sections 6–7. -/
public theorem_wanted exists_polyTime_resolution_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ G : CNF → CNF,
      MetaMathlibExt.ComplexityTheory.IsPolyTime G ∧
      ∀ F : CNF, (∀ C ∈ F, C.width ≤ 3) →
        let r : ℝ := setSize (G F)
        (CNFSat F → ∃ π : List CNFClause,
          IsResolutionRefutation (G F) π ∧ (π.length : ℝ) < r ^ (1 + ε)) ∧
        (¬ CNFSat F → ∀ π : List CNFClause,
          IsResolutionRefutation (G F) π →
            (2 : ℝ) ^ (r ^ (1 / (2 + ε))) < (π.length : ℝ))

end Cslib.Logic.LegacyPL.CNF
