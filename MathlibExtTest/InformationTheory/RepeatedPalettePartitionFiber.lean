/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RepeatedPalettePartitionFiber
import Mathlib.Tactic

open InformationTheory

-- Even two colors are enough for three latent blocks when two linked paint passes are
-- offered in every combination. A single two-color pass would not give three codewords.
example {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq I]
    (M : A → Finset (I × I)) (inj : Function.Injective M) (paint : J → Bool → I → Bool)
    (key : J → A) (mask : ∀ j,M (key j)=Finset.univ.filter fun z => ∀ k,paint j k z.1=paint j k z.2)
    (live : ∀ i,∃ j,M i⊆M (key j)) (p : A → ℝ) (pp : ∀ i,0 < p i) (tot : ∑ i,p i=1)
    (all' : Function.Surjective paint) (a : A) (f : I → Fin 3) (hf : Function.Surjective f)
    (tag : M a=Finset.univ.filter (fun z => f z.1=f z.2)) : ∃ j,key j=a := by
  have h := (repeated_palette_partition_fiber M inj paint key (by
    intro j; rw [mask]; ext z; simp) (fun _ => 1)
    (fun _ => by norm_num) live p pp tot).2.1 all' a 3 f hf tag
  apply h.mpr; decide
