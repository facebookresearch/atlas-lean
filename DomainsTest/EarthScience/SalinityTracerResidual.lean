/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.SalinityTracerResidual
import Mathlib.Tactic.NormNum

/-!
# Tests for the salinity-based two-endmember tracer residual

* `35 g` of salt in a `1000 g` sample is salinity `35` g/kg.
* Between source salinities `30` and `35`, a bottle at `33` is three fifths source B.
* The theorem applies to concrete masses: a bottle halfway in salinity between the sources is
  half source B.
-/

namespace DomainsTest.EarthScience.SalinityTracerResidual

open Domains.EarthScience

example : salinityByMass 35 1000 = 35 := by
  norm_num [salinityByMass, Chemistry.SolutionComposition.massFraction]

example : salinityFractionB 30 35 33 = 3 / 5 := by
  norm_num [salinityFractionB]

example : salinityFractionB (salinityByMass 30 1000) (salinityByMass 40 1000)
    (salinityByMass 35 1000) = 1 / 2 := by
  norm_num [salinityFractionB, salinityByMass, Chemistry.SolutionComposition.massFraction]

end DomainsTest.EarthScience.SalinityTracerResidual
