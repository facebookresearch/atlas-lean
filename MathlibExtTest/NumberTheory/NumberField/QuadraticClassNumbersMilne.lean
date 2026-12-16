/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.QuadraticClassNumbersMilne

open NumberField Module

example {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2)
    {θ : K} (hθ : θ ^ 2 = -163) : classNumber K = 1 := classNumber_of_sq_eq_neg_163 hK hθ

#print axioms classNumber_of_sq_eq_neg_6
#print axioms classNumber_of_sq_eq_neg_43
#print axioms classNumber_of_sq_eq_neg_67
#print axioms classNumber_of_sq_eq_neg_163
