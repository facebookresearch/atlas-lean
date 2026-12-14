/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.PathFiberCircleObstruction
import Mathlib.Tactic

noncomputable section
open TopCat ContinuousMap CategoryTheory Function PathFiberSection

-- Having the right homeomorphism type at *every* point does not supply a product over the base.
example :
    let X := TopCat.of Circle
    let f := 𝟙 X
    ¬∃ e : homotopyFiber f 1 ≃ₜ X × Path (1 : Circle) 1,
      ∀ z, (e z).1 = homotopyFiberToTotal f 1 z := by
  intro X f h; exact circle_no_section.2 ((product_iff f).mp h)

end
