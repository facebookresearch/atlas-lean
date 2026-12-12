/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TwoDeckOmissionGauges
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p q : Fin 4 → ℝ) (g h : Finset (Fin 4) → ℝ) :
    let L := fun (a : Fin 4 → ℝ) (b : Finset (Fin 4) → ℝ) i => a i+∑ j∈univ.erase i,b {i,j}
    let P := fun a b i j => L a b i+L a b j-b {i,j}
    let T := fun a b i j k => L a b i+L a b j+L a b k-b {i,j}-b {i,k}-b {j,k}
    (∀ i j,i≠j → P p g i j=P q h i j+3) →
    (∀ i j k,i≠j → i≠k → j≠k → T p g i j k=T q h i j k+6) →
    (∀ i,p i=q i+4) ∧ ∀ i j,i≠j → h {i,j}=g {i,j}+1 := by
  intro L P T pairs triples
  have eq := (two_deck_omission_gauges (by decide) p q g h 3 6).mp
    ⟨fun i j ne => sub_eq_iff_eq_add'.mpr (pairs i j ne),fun i j k a b c =>
      sub_eq_iff_eq_add'.mpr (triples i j k a b c)⟩
  norm_num at eq; exact ⟨fun i => by linarith only [eq.1 i],fun i j h => by linarith only [eq.2 i j h]⟩
