/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TargetReproductionNumber

/-!
# Tests for the target reproduction number

Witnesses: on two types, targeting the single entry `(0, 1)` keeps that entry of `K` and zeroes
the others; targeting every entry gives the reproduction number of `K`; and the elasticity index
of `R(ω) = ω` at `ω = 3` is `1`.
-/

open Domains.Biology.Epidemiology.TargetReproductionNumber

namespace TargetReproductionNumberTest

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 0 1 = 2 := by
  simp [targetedPart_apply]

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 0 0 = 0 := by
  simp [targetedPart_apply]

example : targetedPart !![(1 : ℝ), 2; 3, 4] {(0, 1)} 1 1 = 0 := by
  simp [targetedPart_apply]

example (K : Matrix (Fin 2) (Fin 2) ℝ) :
    targetReproductionNumber K Set.univ = reproductionNumber K :=
  targetReproductionNumber_univ K

example : elasticityIndex (fun ω : ℝ => ω) 3 = 1 := by
  simp [elasticityIndex]

end TargetReproductionNumberTest
