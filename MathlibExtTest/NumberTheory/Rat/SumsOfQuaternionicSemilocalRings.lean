/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Rat.SumsOfQuaternionicSemilocalRings

/-!
# Tests for Koenigsmann's Definition 7 and Remark 8
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise

namespace SumsOfQuaternionicSemilocalRingsTest

open QuaternionAlgebra

/-- $T_{a,b}$ unfolds to $S_{a,b} + S_{a,b}$. -/
example (a b : ℚ) :
    Rat.reducedTraceSumSet a b = reducedTraceSet ℚ a b + reducedTraceSet ℚ a b := rfl

/-- $R^{[3]}_5 = T_{-1,-5} + T_{2,-5}$. -/
example : Rat.koenigsmannR3 5 = Rat.reducedTraceSumSet (-1) (-5) + Rat.reducedTraceSumSet 2 (-5) :=
  rfl

/-- $R^{[1]}_{p,q} = T_{-2p,q} + T_{2p,q}$. -/
example (p q : ℚ) :
    Rat.koenigsmannR1 p q = Rat.reducedTraceSumSet (-2 * p) q + Rat.reducedTraceSumSet (2 * p) q :=
  rfl

/-- $5 \notin T_{-1,-1}$, by Proposition 6. -/
example : (5 : ℚ) ∉ Rat.reducedTraceSumSet (-1) (-1) := by
  rw [Rat.reducedTraceSumSet_eq (by norm_num) (by norm_num)]
  rintro ⟨-, h⟩
  have := h ⟨by norm_num, by norm_num⟩
  norm_num at this

#check @Rat.reducedTraceSumSet
#check @Rat.reducedTraceSumSet_eq
#check @Rat.koenigsmannR3
#check @Rat.koenigsmannR5
#check @Rat.koenigsmannR7
#check @Rat.koenigsmannR1

end SumsOfQuaternionicSemilocalRingsTest
