/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Modal.ElementaryFrameDecisionProblems

/-!
# Decision bounds for elementary modal frame classes

This module states two decision results for modal satisfiability over first-order definable frame
classes. The encoded problems and the concrete two-variable and universal-Horn syntax are defined
in `CSLibExt.Logics.Modal.ElementaryFrameDecisionProblems`; `GlobalSatisfiable`,
`FiniteGlobalSatisfiable`, and the standard-translation equivalence are reused from
`CSLibExt.Logics.Modal.ElementaryFrames`.

## Main statements

* `Cslib.Modal.ElementaryFrames.twoVariable_globalSatisfiability_decidable`: finite and
  unrestricted global satisfiability coincide and are decidable for frame classes represented in
  two-variable first-order logic.
* `Cslib.Modal.ElementaryFrames.universalHorn_localSatisfiability_mem_pspace`: local
  satisfiability over a universal Horn frame class belongs to PSPACE, equality included.

## References

* [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
  Elementary Modal Logics* (§1, p. 142)][michaliszyn2012satisfiability].
* [M. Mortimer, *On languages with two variables* (pp. 135–140)][mortimer1975languages].
* [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
  (Theorem 2, p. 492)][michaliszyn2012decidable].
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace Cslib.Modal.ElementaryFrames

open Cslib.Decidability Cslib.Complexity.Classes

/-- **Satisfiability over frame classes defined in two-variable logic is decidable.** If a frame
sentence `Φ` is equivalent over nonempty frames to a closed first-order formula using two named
variables, then every globally satisfiable unimodal formula over its frame class has a finite
global model. The encoded global and finite-global satisfiability problems for the fixed `Φ` are
both decidable by multi-stack machines.

Michaliszyn, Otop, and Witkowski recall the standard-translation decidability argument for the
two-variable fragment. The finite-model equivalence stated here uses Mortimer's finite-model
property, which their article does not state. Both problems use the repository's canonical postfix
encoding of unimodal formulas over countably many propositional variables.

Source: [J. Michaliszyn, J. Otop, and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (§1, p. 142)][michaliszyn2012satisfiability] and
[M. Mortimer, *On languages with two variables* (pp. 135–140)][mortimer1975languages]. -/
public theorem_wanted twoVariable_globalSatisfiability_decidable :
    ∀ Φ : frameLanguage.Sentence, IsTwoVariable Φ →
      (∀ φ : Formula ℕ, GlobalSatisfiable Φ φ ↔ FiniteGlobalSatisfiable Φ φ) ∧
      TM2Decidable (fun x => globalSatisfiabilityDecision Φ x = true) ∧
      TM2Decidable (fun x => finiteGlobalSatisfiabilityDecision Φ x = true)

/-- **Local satisfiability over universal Horn frame classes is in PSPACE.** For every frame
sentence equivalent over nonempty frames to a finite conjunction of universally quantified Horn
clauses over the frame relation and equality, the encoded local satisfiability problem for the
fixed sentence belongs to PSPACE.

The source's Theorem 2 also places global satisfiability in EXPTIME; only its local PSPACE clause is
stated here. Its syntax permits equality atoms in premises and conclusions. The decision problem
uses the repository's canonical postfix encoding of unimodal formulas, with malformed encodings
rejected.

Source: [J. Michaliszyn and J. Otop, *Decidable Elementary Modal Logics*
(Theorem 2, p. 492)][michaliszyn2012decidable]. -/
public theorem_wanted universalHorn_localSatisfiability_mem_pspace :
    ∀ Φ : frameLanguage.Sentence, IsUniversalHorn Φ →
      localSatisfiabilityDecision Φ ∈ PSPACE

end Cslib.Modal.ElementaryFrames
