/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.MapBind

/-!
# Tests for the probabilities of `map` and `bind` on a finite type

Point masses: mapping one, and binding one, which applies the kernel.
-/

@[expose] public section

namespace MathlibExtTest.Probability.ProbabilityMassFunction.MapBind

/-- Mapping a point mass: the image of `pure 0` under `Fin.val` is `0` with probability one. -/
example : (((PMF.pure (0 : Fin 2)).map Fin.val) 0).toReal = 1 := by
  rw [PMF.toReal_map_apply_of_fintype]
  simp [PMF.pure_apply]

/-- Binding a point mass is applying the kernel. -/
example (g : Fin 2 → PMF ℕ) (b : ℕ) :
    (((PMF.pure (1 : Fin 2)).bind g) b).toReal = (g 1 b).toReal := by
  rw [PMF.toReal_bind_apply_of_fintype]
  simp [PMF.pure_apply]

end MathlibExtTest.Probability.ProbabilityMassFunction.MapBind
