/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourLaplaceTailBins
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (a b m : ℝ) (pa : 0<a) (pb : 0<b) :
    let bin := fun k m l : ℝ => ∫ x in l..l+1,Real.exp (k*(x-m))
    let W := fun a b m => (![bin a m (-2),bin a m (-1),bin (-b) m 1,bin (-b) m 2] : Fin 4 → ℝ)
    let H := fun a b m i => W a b m i/(∑ j,W a b m j)
    H a b m=H b a (1-m) ↔ a=b ∧ m=1/2 := by
  intro bin W H; have z := four_laplace_tail_bins a b m b a (1-m) pa pb pb pa
  change H a b m=H b a (1-m) ↔ _ at z; rw [z]; constructor
  · rintro ⟨ab,_,eq⟩; exact ⟨ab,by linarith only [eq]⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl,by norm_num⟩
