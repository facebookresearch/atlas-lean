/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SecondArrivalWinnerInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open Set Real MeasureTheory

example (p : Fin 3 → ℝ) (pos : ∀ i,0<p i) (h1 : p 0<p 2) (h2 : p 1≤p 2) :
    let S := fun t : ℝ => (1+t)*exp (-t)
    (∫ x in Ioi (0:ℝ),x*exp (-x)*∏ _j∈univ.erase (2:Fin 3),S x)<
      ∫ x in Ioi (0:ℝ),x*exp (-x)*∏ j∈univ.erase (2:Fin 3),S (x*(p j/p 2)) := by
  intro S
  have h := (second_arrival_winner_inverse (fun _ : Fin 3 => (1:ℝ)) p
    (fun _ => zero_lt_one) pos).2 (by
      rintro ⟨c,_,eq⟩; have a := eq 0; have b := eq 2; linarith only [h1,a,b]) 2 (by
        intro j; fin_cases j <;> simp [h1.le,h2])
  simpa [S] using h
