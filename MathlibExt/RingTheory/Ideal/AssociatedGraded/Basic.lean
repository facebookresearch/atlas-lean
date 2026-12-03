/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.RingTheory.Ideal.AdicAssociatedGraded

/-!
# Associated-graded pieces of an ideal

For an ideal `I` in a commutative ring, the canonical degree-`n` piece is
`I ^ n / I ^ (n + 1)`. The ideal-adic symbol is surjective and vanishes
precisely on the next ideal power.

These results use the canonical ideal-adic piece, direct-sum carrier and
symbol, including their existing graded multiplication. The older names
are retained as deprecated compatibility declarations.

## Main declarations

* `Ideal.adicSymbol_surjective`
* `Ideal.adicSymbol_eq_zero_iff`

Place: Algebra/graded-structures
-/

@[expose] public section

set_option autoImplicit false

open scoped DirectSum

namespace Ideal

universe u

variable {R : Type u} [CommRing R]

/-- Every class in the degree-`n` ideal-adic piece is the symbol of an
element of `I ^ n`. -/
theorem adicSymbol_surjective (I : Ideal R) (n : ℕ) :
    Function.Surjective (adicSymbol I n) :=
  Submodule.mkQ_surjective _

/-- The degree-`n` symbol of a representative vanishes exactly when the
representative belongs to `I ^ (n + 1)`. -/
theorem adicSymbol_eq_zero_iff (I : Ideal R) (n : ℕ)
    (x : (I ^ n : Ideal R)) :
    adicSymbol I n x = 0 ↔ (x : R) ∈ I ^ (n + 1) := by
  rw [adicSymbol_apply, Submodule.Quotient.mk_eq_zero]
  simp [Submodule.mem_smul_top_iff, pow_succ']

/-- The degree-`n` piece `I ^ n / I ^ (n + 1)` of the associated graded
ring, presented as a quotient of the ideal `I ^ n` by `I • ⊤`. -/
@[deprecated adicGradedPiece (since := "2026-12-03")]
abbrev AssociatedGradedPiece (I : Ideal R) (n : ℕ) : Type u :=
  I.adicGradedPiece n

/-- The canonical ideal-adic associated-graded carrier, with its existing
graded-ring structure. -/
@[deprecated adicAssociatedGraded (since := "2026-12-03")]
noncomputable abbrev AssociatedGraded (I : Ideal R) : Type u :=
  I.adicAssociatedGraded

/-- The class of an element of `I ^ n` in the degree-`n` associated-graded
piece. -/
@[deprecated adicSymbol (since := "2026-12-03")]
abbrev initialForm (I : Ideal R) (n : ℕ) :
    (I ^ n : Ideal R) →ₗ[R] I.adicGradedPiece n :=
  I.adicSymbol n

attribute [simp] adicSymbol_apply

@[deprecated adicSymbol_apply (since := "2026-12-03")]
alias initialForm_apply := adicSymbol_apply

/-- Every class in a graded piece has a representative in `I ^ n`. -/
@[deprecated adicSymbol_surjective (since := "2026-12-03")]
alias initialForm_surjective := adicSymbol_surjective

/-- An initial form vanishes exactly when its representative lies in the
next ideal power. -/
@[deprecated adicSymbol_eq_zero_iff (since := "2026-12-03")]
alias initialForm_eq_zero_iff := adicSymbol_eq_zero_iff

end Ideal
