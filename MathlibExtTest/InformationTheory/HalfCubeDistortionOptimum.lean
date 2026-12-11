/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HalfCubeDistortionOptimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open InformationTheory Finset

-- With 512 messages all deterministic ten-bit codes incur at least 512 bit errors
-- across the 1024 source words, and dropping the first coordinate reaches the bound.
example : let X := Bool × (Fin 9 → Bool)
    let C := fun (f : X → Fin 9 → Bool) (g : (Fin 9 → Bool) → X) =>
      ∑ x, ((if x.1 = (g (f x)).1 then 0 else 1) + hammingDist x.2 (g (f x)).2)
    IsLeast {z : ℕ | ∃ f g, C f g = z} 512 := by
  intro X C
  have h := half_cube_distortion_optimum 9
  refine ⟨⟨Prod.snd,fun w => (false,w),h.1⟩,?_⟩
  rintro _ ⟨f,g,rfl⟩; exact (h.2 f g).1
