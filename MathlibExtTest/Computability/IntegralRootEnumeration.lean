/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.IntegralRootEnumeration
meta import MathlibExt.Computability.IntegralRootEnumeration

/-! # Tests of signed root certificates and shell counts -/

namespace MathlibExtTest.IntegralRootEnumeration

open IntegerRootSearch Finset

-- x²−4 at −2, also accepting a redundant signed encoding of the same root.
private def squareMinusFour : Code := (1, [((1,0), [0,0]), ((0,4), [])])

#guard checksRoot squareMinusFour [(0,2)]
#guard checksRoot squareMinusFour [(3,5)]
#guard !checksRoot squareMinusFour [(1,0)]
#guard !checksRoot squareMinusFour []
#guard !checksRoot squareMinusFour [(0,2), (0,0)]

example {p : Code} {xs : List (ℕ × ℕ)} (h : checksRoot p xs = true) :
    ∃ x, MvPolynomial.eval x (polynomial p) = 0 := ⟨_, ((checksRoot_iff ..).mp h).2⟩

-- A constant polynomial in zero variables has exactly one possible input, the empty tuple.
#guard checksRoot (0, [((5,5), [])]) []
#guard !checksRoot (0, [((1,0), [])]) []
#guard checksRoot (0, [((1,0), [7])]) []

example : let box (r : ℕ) := Fintype.piFinset (fun _ : Fin 2 => Icc (-(r : ℤ)) (r : ℤ))
    ((box 2) \ (box 1)).card = 16 := shell_card 2 1

example (d : ℕ) : let box (r : ℕ) := Fintype.piFinset (fun _ : Fin 0 => Icc (-(r : ℤ)) (r : ℤ))
    ((box (d+1)) \ (box d)).card = 0 := by simp

end MathlibExtTest.IntegralRootEnumeration
