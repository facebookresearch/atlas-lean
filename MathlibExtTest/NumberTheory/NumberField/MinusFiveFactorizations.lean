/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.MinusFiveFactorizations

example : Irreducible (2 : ℤ√(-5 : ℤ)) ∧ ¬Prime (2 : ℤ√(-5 : ℤ)) :=
  ⟨Zsqrtd.minus_five_irreducible_factorizations.2.2.1,
    Zsqrtd.minus_five_irreducible_factorizations.2.2.2.2.2.2.2.2⟩
