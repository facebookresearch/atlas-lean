/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.ResolutionSpace
public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Data.Finset.Dedup

@[expose] public section

namespace MathlibExt.Logic.ResolutionSpaceWanted

open Cslib.Logic.LegacyPL

/-- The prerequisite width agrees with the cardinality of a set-based clause. -/
theorem width_toList (C : ResolutionSpace.Clause) : CNFClause.width C.toList = C.card := by
  simp [CNFClause.width]

/-- Export list-based derivation lines, including conversions between equal literal sets.
A download exports its matching input clauses and a normalized representative; an inference
exports the prerequisite resolvent and a normalized representative. -/
noncomputable def commandLines (F : CNF) : ResolutionSpace.Command → List CNFClause
  | .download C => (F.filter fun D => D.toFinset = C) ++ [C.toList]
  | .resolve x C D =>
      [CNFClause.resolvent x C.toList D.toList,
        (ResolutionSpace.Command.resolvent x C D).toList]
  | .erase _ => []

/-- Erasures disappear when exporting the configuration trace as a list derivation. -/
noncomputable def derivedLines (F : CNF) (steps : List ResolutionSpace.Command) :
    List CNFClause := steps.flatMap (commandLines F)

/-- `false` permits every refutation; `true` requires single use before erasure. -/
abbrev AdmissibleRefutation (F : CNF) (treeLike : Bool) :=
  {π : ResolutionSpace.Refutation (F.map List.toFinset) // treeLike = true → π.TreeLike}

/-- Variable and total space of refuting a finite CNF formula are the respective minimum
peaks over configuration refutations; `treeLike = true` gives the tree-like variants.
The infima are in `ℕ∞`, with value `⊤` when no admissible refutation exists.

The imported configuration model stores finite sets of finite literal sets. Thus permutations
and repeated literals in input lists denote the same clause. Variable space counts distinct
variables irrespective of polarity; total space counts each signed literal once per containing
clause, with repetitions counted across different clauses. Clause space counts distinct clauses,
and configuration width agrees with the prerequisite's distinct-literal width. Peaks include
both endpoints. Refutations start with empty memory, end containing the empty clause, and use
only axiom downloads, resolution inferences retaining their premises, and erasures. Length counts
downloads and inferences. Tree-like refutations use each parent at most once during its stay in
memory, with redundant insertions retaining use status and explicit erasure resetting it.

The final condition connects each trace to `CNF.IsResolutionRefutation`. Exported lines may
include weakening steps to convert list representatives with equal literal sets; these are not
configuration commands and do not contribute to configuration length or space. A prefix is used
because a trace may continue after first deriving the empty clause.

Sources: J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*,
LMCS 9(3:15), 2013, Definitions 2.1, 2.2, 2.4 and Remark 2.5,
https://arxiv.org/abs/1307.3913v3; I. Bonacina, *Total space in resolution is at least
width squared*, ICALP 2016, Sections 1–2, https://doi.org/10.4230/LIPIcs.ICALP.2016.56. -/
public def_wanted minimumSpaces (F : CNF) (treeLike : Bool) :
    {spaces : ℕ∞ × ℕ∞ //
      spaces.1 = (⨅ π : AdmissibleRefutation F treeLike,
        (π.val.peak ResolutionSpace.Configuration.variableSpace : ℕ∞)) ∧
      spaces.2 = (⨅ π : AdmissibleRefutation F treeLike,
        (π.val.peak ResolutionSpace.Configuration.totalSpace : ℕ∞)) ∧
      ∀ π : ResolutionSpace.Refutation (F.map List.toFinset),
        ∃ n ≤ (derivedLines F π.steps).length,
          F.IsResolutionRefutation ((derivedLines F π.steps).take n)}

end MathlibExt.Logic.ResolutionSpaceWanted
