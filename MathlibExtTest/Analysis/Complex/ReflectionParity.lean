/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.Complex.ReflectionParity

/-! Tests for `MathlibExt.Analysis.Complex.ReflectionParity`. -/

namespace MathlibExtTest.ReflectionParity

#check @Complex.neg_one_pow_analyticOrderNatAt_of_reflection
#check @Complex.neg_one_pow_analyticOrderNatAt_one_of_functional_equation
#check @Complex.even_analyticOrderNatAt_one_iff_of_functional_equation
#check @Complex.odd_analyticOrderNatAt_one_iff_of_functional_equation

-- `F s = s - 1` satisfies `F s = -F (2 - s)`, so it vanishes to odd order at `1`.
example : Odd (analyticOrderNatAt (fun s : ℂ => s - 1) 1) :=
  (Complex.odd_analyticOrderNatAt_one_iff_of_functional_equation (w := -1)
    (by fun_prop) ⟨0, by norm_num⟩ (fun s => by ring)).2 rfl

-- `F s = 1` satisfies `F s = F (2 - s)`, so it vanishes to even order at `1`.
example : Even (analyticOrderNatAt (fun _ : ℂ => (1 : ℂ)) 1) :=
  (Complex.even_analyticOrderNatAt_one_iff_of_functional_equation (w := 1)
    (by fun_prop) ⟨0, one_ne_zero⟩ (fun _ => by ring)).2 rfl

end MathlibExtTest.ReflectionParity
