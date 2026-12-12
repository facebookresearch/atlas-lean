/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BlockSurvivalIncidenceProducts
import Mathlib.Tactic

/-! # Shared point survival in finite set systems

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.2, intersecting set designs, pp. 73–74; §2.3.1, independent trials, pp. 24–25. Vadhan asks about small intersections in designs. The block-survival experiment and the identifiable products by incidence type are proved here. -/

namespace BlockSurvivalIncidenceProductsTest
open MathlibExt.Probability.BlockSurvivalIncidenceProducts
example : joint (fun _ : Bool ↦ ({true} : Finset Bool)) (fun b ↦ if b then 1/2 else 1/3)
    {true}=joint (fun _ : Unit ↦ ({true} : Finset Bool)) (fun _ ↦ 1/6) {true} := by
  norm_num [joint,Fintype.prod_bool]
end BlockSurvivalIncidenceProductsTest
