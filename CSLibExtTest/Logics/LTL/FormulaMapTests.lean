/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.LTL.FormulaMap

set_option autoImplicit false

namespace Cslib.LTL.FormulaMapTests

open Cslib.LTL

-- Renaming acts on atoms only: `G (p → F q)` becomes `G (f p → F (f q))`.
example (f : Bool → ℕ) :
    (Formula.always (Formula.imp (.atom true) (Formula.eventually (.atom false)))).map f =
      Formula.always (Formula.imp (.atom (f true)) (Formula.eventually (.atom (f false)))) :=
  rfl

-- A renaming that identifies two atoms: on the word that is constantly `{0}`, the formula
-- `true ∧ ¬false` fails once both atoms are sent to `0`, although it holds under the identity.
example : ¬ Word.Satisfies (fun σ (a : ℕ) => a ∈ σ) (⟨fun _ => {0}⟩ : ωSequence (Set ℕ))
    ((Formula.and (.atom true) (.not (.atom false))).map fun _ => 0) := by
  rw [Word.satisfies_formula_map]
  simp [Word.Satisfies]

example : Word.Satisfies (fun σ (a : Bool) => a ∈ σ) (⟨fun _ => {true}⟩ : ωSequence (Set Bool))
    (Formula.and (.atom true) (.not (.atom false))) := by
  simp [Word.Satisfies]

-- The satisfaction lemma moves the renaming into the valuation, also under `until`.
example (w : ωSequence (Set ℕ)) :
    Word.Satisfies (fun σ a => a ∈ σ) w ((Formula.until (.atom 1) (.atom 2)).map (· + 1)) ↔
      Word.Satisfies (fun σ a => a + 1 ∈ σ) w (Formula.until (.atom 1) (.atom 2)) :=
  Word.satisfies_formula_map _ _ _

end Cslib.LTL.FormulaMapTests
