/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
import MathlibExt.GroupTheory.ThompsonGroupHowson

@[expose] public section

/-!
# Thompson's group `F` via the Cannon–Floyd–Parry presentation

Thompson's group `F` as the quotient of the free group on two generators `A = x₀`, `B = x₁` by
the normal closure of the two relators of the Cannon–Floyd–Parry finite presentation
`F = ⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`
(J. W. Cannon, W. J. Floyd, W. R. Parry, *Introductory notes on Richard Thompson's groups*,
Enseign. Math. 42 (1996)).

The alias below gives this presentation a single shared name.
-/

namespace CannonFloydParry

/-- Thompson's group `F`, via the Cannon–Floyd–Parry finite presentation
`F = ⟨A, B | [AB⁻¹, A⁻¹BA], [AB⁻¹, A⁻²BA²]⟩`. -/
abbrev ThompsonGroupF : Type :=
  MathlibExt.GroupTheory.ThompsonGroupHowsonKourovka19Problem40Wanted.ThompsonF

end CannonFloydParry
