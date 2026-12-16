/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CubicMinusThirtyOneSplitting

open NumberField Polynomial

example {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (ht : Algebra.adjoin ℤ {θ} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 + X + 1) : (primeDecompositionProfile K 47 (by decide)).card = 3 := by
  rw [(cubic_minus_thirty_one_splitting θ ht hm).2.2.2]; rfl

#print axioms cubic_minus_thirty_one_splitting
