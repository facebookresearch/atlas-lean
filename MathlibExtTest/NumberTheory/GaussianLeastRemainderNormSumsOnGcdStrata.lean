/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussianLeastRemainderNormSumsOnGcdStrata

open MetaMathlibExt

example :
    (∑ᶠ q : {q : GaussianInt ⧸ Ideal.span {(⟨2, -4⟩ : GaussianInt)} // IsUnit q},
      ((sInf {n : ℕ | ∃ x : GaussianInt, Ideal.Quotient.mk _ x = q.val ∧
        x.norm.natAbs = n} : ℕ) : ℤ)) = 24 := gaussian_least_remainder_examples.2.2.2
