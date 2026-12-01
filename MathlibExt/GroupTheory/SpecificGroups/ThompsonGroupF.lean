/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# Thompson's group `F` via the Cannon–Floyd–Parry presentation

Thompson's group `F` as the quotient of the free group on two generators `A = x₀`, `B = x₁` by
the normal closure of the two relators of the Cannon–Floyd–Parry finite presentation
`F = ⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`
(J. W. Cannon, W. J. Floyd, W. R. Parry, *Introductory notes on Richard Thompson's groups*,
Enseign. Math. 42 (1996)).

These declarations were relocated unchanged, apart from the namespace, from the statement of the
Thompson group `F` amenability conjecture entry, so that the statements that use this
presentation share one definition.
-/

namespace CannonFloydParry

/-- First generator `A = x₀` of Thompson's group `F`, as an element of `FreeGroup (Fin 2)`. -/
def genA : FreeGroup (Fin 2) := FreeGroup.of 0

/-- Second generator `B = x₁` of Thompson's group `F`, as an element of `FreeGroup (Fin 2)`. -/
def genB : FreeGroup (Fin 2) := FreeGroup.of 1

/-- First relator `[AB⁻¹, A⁻¹BA]` of the Cannon–Floyd–Parry finite presentation,
written out as `x * y * x⁻¹ * y⁻¹`. -/
def relator₁ : FreeGroup (Fin 2) :=
  (genA * genB⁻¹) * (genA⁻¹ * genB * genA) * (genA * genB⁻¹)⁻¹ * (genA⁻¹ * genB * genA)⁻¹

/-- Second relator `[AB⁻¹, A⁻²BA²]` of the Cannon–Floyd–Parry finite presentation,
written out as `x * y * x⁻¹ * y⁻¹`. -/
def relator₂ : FreeGroup (Fin 2) :=
  (genA * genB⁻¹) * (genA⁻¹ * genA⁻¹ * genB * genA * genA) *
    (genA * genB⁻¹)⁻¹ * (genA⁻¹ * genA⁻¹ * genB * genA * genA)⁻¹

/-- Thompson's group `F`, via the Cannon–Floyd–Parry finite presentation
`F = ⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`. -/
abbrev ThompsonGroupF : Type :=
  FreeGroup (Fin 2) ⧸ Subgroup.normalClosure {relator₁, relator₂}

end CannonFloydParry
