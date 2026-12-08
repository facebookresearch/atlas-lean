/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.CTLStar.Basic

/-!
# CTL* formula substitution

Syntactic replacement of a CTL* state subformula by one fresh atom. We adjoin the atom
`none` to the alphabet and inject the original atoms with `some`.
-/

@[expose] public section

namespace Cslib.CTLStar

variable {Atom : Type*}

mutual

/-- **Replacement in a CTL* state formula.** Replace every syntactic occurrence of `ψ` in `φ`
by the fresh atom `none`, including a match at the root. Embed all retained atoms by `some`. -/
noncomputable def StateFormula.replaceStateSubformula (φ ψ : StateFormula Atom) :
    StateFormula (Option Atom) :=
  open Classical in
  if φ = ψ then .atom none else
    match φ with
    | .atom a => .atom (some a)
    | .top => .top
    | .not θ => .not (θ.replaceStateSubformula ψ)
    | .and θ χ => .and (θ.replaceStateSubformula ψ) (χ.replaceStateSubformula ψ)
    | .exists π => .exists (PathFormula.replaceStateSubformula π ψ)
    | .forall π => .forall (PathFormula.replaceStateSubformula π ψ)
termination_by structural φ

/-- **Replacement in a CTL* path formula.** Replace every syntactic occurrence of the state
formula `ψ` in `π` by the fresh atom `none`, descending into embedded state formulas and embedding
all retained atoms by `some`. -/
noncomputable def PathFormula.replaceStateSubformula (π : PathFormula Atom)
    (ψ : StateFormula Atom) : PathFormula (Option Atom) :=
  match π with
  | .state φ => .state (φ.replaceStateSubformula ψ)
  | .not ρ => .not (ρ.replaceStateSubformula ψ)
  | .and ρ σ => .and (ρ.replaceStateSubformula ψ) (σ.replaceStateSubformula ψ)
  | .next ρ => .next (ρ.replaceStateSubformula ψ)
  | .until ρ σ => .until (ρ.replaceStateSubformula ψ) (σ.replaceStateSubformula ψ)
termination_by structural π

end

/-- **Replacement at a matching state root.** Replacing a state formula in itself gives just
the fresh atom `none`. -/
@[simp] theorem StateFormula.replaceStateSubformula_self (ψ : StateFormula Atom) :
    ψ.replaceStateSubformula ψ = .atom none := by
  rw [StateFormula.replaceStateSubformula.eq_def, ite_eq_left rfl]

/-- **Replacement below a nonmatching state root.** If `φ ≠ ψ`, replacement keeps the outer
constructor of `φ`, injecting an old atom via `some` or recursing into the operands. -/
theorem StateFormula.replaceStateSubformula_of_ne {ψ φ : StateFormula Atom} (h : φ ≠ ψ) :
    φ.replaceStateSubformula ψ =
      match φ with
      | .atom a => .atom (some a)
      | .top => .top
      | .not θ => .not (θ.replaceStateSubformula ψ)
      | .and θ χ => .and (θ.replaceStateSubformula ψ) (χ.replaceStateSubformula ψ)
      | .exists π => .exists (π.replaceStateSubformula ψ)
      | .forall π => .forall (π.replaceStateSubformula ψ) := by
  cases φ <;> rw [StateFormula.replaceStateSubformula.eq_def, ite_eq_right h]

/-- **Replacement at a path root.** Replacement preserves the outer path constructor and acts
on each operand, using state replacement at a state embedding. -/
theorem PathFormula.replaceStateSubformula_eq (π : PathFormula Atom) (ψ : StateFormula Atom) :
    π.replaceStateSubformula ψ =
      match π with
      | .state φ => .state (φ.replaceStateSubformula ψ)
      | .not ρ => .not (ρ.replaceStateSubformula ψ)
      | .and ρ σ => .and (ρ.replaceStateSubformula ψ) (σ.replaceStateSubformula ψ)
      | .next ρ => .next (ρ.replaceStateSubformula ψ)
      | .until ρ σ => .until (ρ.replaceStateSubformula ψ) (σ.replaceStateSubformula ψ) := by
  cases π <;> rw [PathFormula.replaceStateSubformula]

end Cslib.CTLStar
