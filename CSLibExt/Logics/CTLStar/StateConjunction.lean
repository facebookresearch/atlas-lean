/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStar.Basic

/-! # Conjunction in CTL* state formulas -/

public section

namespace Cslib.CTLStar

variable {State Label Atom : Type*} {M : LTS State Label} {v : State → Atom → Prop}

/-- **State conjunction satisfaction.** A conjunction holds at a state exactly when both
operands hold there. -/
theorem stateSat_and_iff (φ ψ : StateFormula Atom) (s : State) :
    StateSat M v (.and φ ψ) s ↔ StateSat M v φ s ∧ StateSat M v ψ s := Iff.rfl

end Cslib.CTLStar
