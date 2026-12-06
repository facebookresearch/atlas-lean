/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.ElementaryFrames
public import Mathlib.ModelTheory.Complexity

@[expose] public section

namespace MathlibExt.Logic.GlobalSatisfiabilityElementaryFramesWanted

open Cslib.Modal Cslib.Modal.ElementaryFrames

universe u

/-- The elementary modal problems for a fixed first-order sentence `Φ` over one binary
relation, with equality allowed. The first component classifies sentences syntactically as
finite universal prefixes of quantifier-free formulas; the second and third components are
`𝒦_Φ`-SAT and `𝒦_Φ`-FINSAT, with the modal formula as their input.

Atoms are indexed by `ℕ`, a countably infinite set. `Formula` supplies Boolean connectives
and the dual modal operators. `KripkeModel` includes nonemptiness of its world type.
Global satisfiability requires a valuation making the formula true at every world of some
frame realizing `Φ`; finite global satisfiability additionally requires a finite world type.
The world type ranges over any chosen universe, independently of the atom type.

Source: J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability
in Elementary Modal Logics", GandALF 2012, EPTCS 96, pp. 141–154, §1,
https://doi.org/10.4204/EPTCS.96.11; https://arxiv.org/abs/1210.2481v1.
-/
public def_wanted elementaryModalProblems (Φ : frameLanguage.Sentence) :
    { problems : Prop × (Formula ℕ → Prop) × (Formula ℕ → Prop) //
      (problems.1 ↔ ∃ (n : ℕ) (ψ : frameLanguage.BoundedFormula Empty n),
        ψ.IsQF ∧ ψ.alls = Φ) ∧
      (∀ φ : Formula ℕ, problems.2.1 φ ↔
        ∃ (W : Type u) (M : KripkeModel W ℕ), FrameModels M Φ ∧ M.Valid φ) ∧
      (∀ φ : Formula ℕ, problems.2.2 φ ↔
        ∃ (W : Type u) (M : KripkeModel W ℕ),
          Finite W ∧ FrameModels M Φ ∧ M.Valid φ) }

end MathlibExt.Logic.GlobalSatisfiabilityElementaryFramesWanted
