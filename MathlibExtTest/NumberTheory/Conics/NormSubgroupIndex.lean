/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.NormSubgroupIndex

example : (Padic.quadraticNormSubgroup (1 : ℚ_[2]ˣ)).index = 1 := by
  classical
  simpa using Padic.quadraticNormSubgroup_index (1 : ℚ_[2]ˣ)

example (b : ℚ_[2]ˣ) (hb : ¬IsSquare b) : (Padic.quadraticNormSubgroup b).index = 2 := by
  classical
  simpa [hb] using Padic.quadraticNormSubgroup_index b
