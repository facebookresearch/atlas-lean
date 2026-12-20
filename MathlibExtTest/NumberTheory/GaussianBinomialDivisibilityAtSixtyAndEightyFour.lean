/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.NumberTheory.GaussianBinomialDivisibilityAtSixtyAndEightyFour

#print axioms MetaMathlibExt.divisibility_chains_among_gaussian_coefficients_at_sixty_and_eighty_four

namespace MetaMathlibExt.MurtyGaussian

example : N true = 84 := by decide

-- For n = 60 and k = 1 the factors are the Φ_d with d > 1 dividing 60.
example : orders false ⟨0, by decide⟩ = {2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} := by
  decide +kernel

-- G(84, 16) divides G(84, 17), but G(84, 17) does not divide G(84, 16).
example : divides true ⟨15, by decide⟩ ⟨16, by decide⟩ = true := by decide +kernel
example : divides true ⟨16, by decide⟩ ⟨15, by decide⟩ = false := by decide +kernel

example : (pairs false).card = 37 := by decide +kernel

end MetaMathlibExt.MurtyGaussian
