/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ZModAddCharSum

@[expose] public section

/-!
# Tests for `MathlibExt.Analysis.Fourier.ZModAddCharSum`
-/

namespace MathlibExtTest.Analysis.Fourier.ZModAddCharSum

open MetaMathlibExt

-- A character sum of a nonzero linear form vanishes.
example (c : Fin 2 → ZMod 5) (hc : c ≠ 0) :
    (∑ z : Fin 2 → ZMod 5, ZMod.stdAddChar (∑ i, c i * z i)) = 0 := by
  rw [sum_stdAddChar_dot]
  simp [hc]

end MathlibExtTest.Analysis.Fourier.ZModAddCharSum
