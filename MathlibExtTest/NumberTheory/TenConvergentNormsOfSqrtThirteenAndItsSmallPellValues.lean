/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TenConvergentNormsOfSqrtThirteenAndItsSmallPellValues

open MetaMathlibExt

example (n : ℕ) : (GenContFract.of (Real.sqrt 13)).dens (n + 5) =
    5 * (GenContFract.of (Real.sqrt 13)).nums n + 18 * (GenContFract.of (Real.sqrt 13)).dens n :=
  (ten_convergent_norms_of_sqrt_thirteen_and_its_small_pell_values.2.1 n).2
