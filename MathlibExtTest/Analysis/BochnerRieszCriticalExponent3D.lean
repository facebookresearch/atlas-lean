/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.BochnerRieszCriticalExponent3D

/-! # Tests for the three-dimensional Bochner--Riesz critical exponent -/

open MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted

#check @MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted.establishedLowerBound_holds
#print axioms MathlibExt.Analysis.BochnerRieszCriticalExponent3DWanted.establishedLowerBound_holds

example : (3 : ENNReal) ≤ C77 := establishedLowerBound_holds

-- Every admissible threshold is at least `3`, so `2` is not admissible.
example : ¬ AdmissibleGamma 2 := fun h => absurd h.1 (by norm_num)
