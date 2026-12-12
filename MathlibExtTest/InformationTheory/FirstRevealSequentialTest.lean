/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FirstRevealSequentialTest
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- Three forced observations under the fair experiment still cost 1/16 Bayes error,
-- although waiting for a revelation has mean two under either hypothesis.
example : let m := fun (b : Bool) (w : Fin 3 → Option Bool) =>
      ∏ i, (if w i=none then (1/2:ℝ) else if w i=some b then 1/2 else 0)
    IsLeast (Set.range (fun g : (Fin 3 → Option Bool) → Bool =>
      ∑ w, if g w then (1/2)*m false w else (1/2)*m true w)) (1/16) := by
  intro m
  have h := (first_reveal_sequential_test (fun _ => (1/2:ℝ))
    (by intro b;constructor <;> norm_num) (π := 1/2) ⟨by norm_num,by norm_num⟩).2.2 3
  simpa only [m,show (1:ℝ)-1/2=1/2 by norm_num,
    show (1/2:ℝ)*(1/2)^3=1/16 by norm_num,min_self] using h
