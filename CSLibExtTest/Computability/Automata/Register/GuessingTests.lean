/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.Register.Guessing
import CSLibExt.Computability.Automata.Register.RepeatedLetter

namespace Cslib.Automata.Register.GuessingTests

open Cslib.Automata.Register

/-! ### Guards over old registers, the guessed atom, and the input -/

-- The guessed atom is the last register variable; the old registers come first.
example (a : Fin 1 → Option ℕ) (y : ℕ) : QFFormula.guessVal a y (Fin.last 1) = some y := by simp
example (y : ℕ) : QFFormula.guessVal (fun _ : Fin 1 => some 7) y (Fin.castSucc 0) = some 7 :=
  QFFormula.guessVal_castSucc _ _ 0

-- A lifted ordinary guard ignores the guessed atom: `x = x₁` with `x₁ = 3`, whatever `y` is.
example : QFFormula.evalPartial (eqStructure ℕ) (QFFormula.guessVal (fun _ => some 3) 100) 3
    (regEqGuard eqSig).liftRegs := by
  rw [QFFormula.evalPartial_liftRegs, evalPartial_regEqGuard]

example : ¬QFFormula.evalPartial (eqStructure ℕ) (QFFormula.guessVal (fun _ => some 3) 4) 4
    (regEqGuard eqSig).liftRegs := by
  rw [QFFormula.evalPartial_liftRegs, evalPartial_regEqGuard]
  decide

-- A lifted guard on an empty register is false, as in Section 2.
example : ¬QFFormula.evalPartial (eqStructure ℕ) (QFFormula.guessVal (fun _ => none) 3) 3
    (regEqGuard eqSig).liftRegs := by
  rw [QFFormula.evalPartial_liftRegs]
  rintro ⟨h, -⟩
  simp [regEqGuard, QFFormula.usedRegs] at h

/-! ### Automata without guessing embed -/

example : ((firstRepeatedDRA (eqStructure ℕ) Unit).toGuessing).language =
    (firstRepeated : Language (Unit × ℕ)) := by
  rw [RegisterAutomaton.language_toGuessing, firstRepeatedDRA_language]

example : IsOneGuessingNRARecognizable (eqStructure ℕ) (lastRepeated : Language (Unit × ℕ)) :=
  isOneNRARecognizable_lastRepeated.toGuessing

-- Languages of automata with guessing are equivariant.
example {Q : Type} (A : GuessingAutomaton (eqStructure ℕ) Unit Q 1) :
    IsEquivariantLang (RelAut (eqStructure ℕ)) A.language :=
  A.language_equivariant

end Cslib.Automata.Register.GuessingTests
