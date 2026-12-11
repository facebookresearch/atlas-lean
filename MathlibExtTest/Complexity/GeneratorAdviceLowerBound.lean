/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeneratorAdviceLowerBound
import Mathlib.Tactic

namespace GeneratorAdviceLowerBoundTest
open Complexity.GeneratorAdviceLowerBound Finset

-- The range-union inequality allows these sizes at equality: (1−1/4)8=(2+1)2.
-- Counting all 5-symbol tests rules them out regardless of which table and decoder are used.
example (G : Fin 16 → Fin 2 → Fin 8) (dec : Finset (Fin 8) → Fin 2 → Fin 16) :
    ¬ Covers G (1/4) dec := by
  intro h
  have hp := target_count h (t := 5) (by decide) (by decide) (by norm_num)
  have H := hp.1.trans hp.2
  norm_num [Nat.choose] at H

-- Both seeds collide in each row, so ranges, not labeled paths, contribute to the exact sum.
example (x : Fin 8) : (support (fun (i : Fin 8) (_ : Bool) ↦ i) x).card = 1 := by
  simp [support]

-- The more-rows-than-advice hypothesis is essential. Advice can simply name the truth
-- table, no matter how many output bits the generator writes or how few coins it uses.
example {X D Y : Type*} [Fintype D] [Fintype Y] [DecidableEq Y] (G : X → D → Y) (e : ℝ) :
    Covers G e (fun (_ : Finset Y) (a : X) ↦ a) := fun _ x _ ↦ ⟨x,rfl⟩

end GeneratorAdviceLowerBoundTest
