/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShiftProduct
public import Mathlib.Probability.UniformOn

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Dynamics.Ergodic.BernoulliShift

namespace MathlibExtTest.Dynamics.Ergodic.BernoulliShiftProduct

-- A fair coin-tossing shift times an independent shift on three letters is ergodic.
example : Ergodic (Prod.map shift shift)
    ((Measure.infinitePi fun _ : ℕ => uniformOn (Set.univ : Set Bool)).prod
      (Measure.infinitePi fun _ : ℕ => uniformOn (Set.univ : Set (Fin 3)))) :=
  ergodic_prodMap_shift (ergodic_shift _) _

end MathlibExtTest.Dynamics.Ergodic.BernoulliShiftProduct
