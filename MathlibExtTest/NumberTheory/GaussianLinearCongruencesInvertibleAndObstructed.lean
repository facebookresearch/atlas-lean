/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianLinearCongruencesInvertibleAndObstructed

open MetaMathlibExt

example : ¬IsUnit (Ideal.Quotient.mk (Ideal.span {(⟨11,3⟩ : GaussianInt)}) ⟨1,8⟩) :=
  gaussian_linear_congruences_invertible_and_obstructed.2.2.2.2.2

-- The explicit inverse: the residues of `7 + 3i` and `57 - 46i` multiply to `1` modulo `10 + 91i`.
example :
    (Ideal.Quotient.mk (Ideal.span {(⟨10, 91⟩ : GaussianInt)}) ⟨7, 3⟩ *
      Ideal.Quotient.mk (Ideal.span {(⟨10, 91⟩ : GaussianInt)}) ⟨57, -46⟩ :
        GaussianInt ⧸ Ideal.span {(⟨10, 91⟩ : GaussianInt)}) = 1 :=
  gaussian_linear_congruences_invertible_and_obstructed.2.1
