/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SmallNegativeCubicClassNumber

open NumberField

-- The two discriminants in Milne's example satisfy the criterion.
example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 3)
    (hd : discr K = -23 ∨ discr K = -31) : classNumber K = 1 :=
  classNumber_eq_one_of_cubic_discr K hK (by omega) (by omega)

#print axioms NumberField.classNumber_eq_one_of_cubic_discr
