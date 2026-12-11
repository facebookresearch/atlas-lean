/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HeterogeneousRepetitionTriad
import Mathlib.Tactic

open Finset InformationTheory

-- Two much noisier copies degrade a majority decoder; a decoder using only the
-- first copy reaches the best possible error 1/20.
example : let a : ℝ := 1/20
    let b : ℝ := 2/5
    let c : ℝ := 2/5
    let bit := fun (r : ℝ) (e : Bool) => if e then r else 1-r
    let W := fun (i j k : Bool) => bit a i * bit b j * bit c k
    let L := fun g : Bool → Bool → Bool → ℝ => (∑ i, ∑ j, ∑ k,
      (W i j k*g i j k+W (!i) (!j) (!k)*(1-g i j k)))/2
    IsLeast {z | ∃ g, (∀ i j k, g i j k ∈ Set.Icc 0 1) ∧ L g = z} (1/20) ∧
      (1/20:ℝ) < L (fun i j k => if (i && j) || (i && k) || (j && k) then 1 else 0) := by
  intro a b c bit W L
  have h := heterogeneous_repetition_triad a b c (by norm_num [a]) (by norm_num [a,b])
    (by norm_num [b,c]) (by norm_num [c])
  have val : min a (a*b+a*c+b*c-2*a*b*c) = 1/20 := by norm_num [a,b,c]
  have opt := h.1; rw [val] at opt
  refine ⟨opt,?_⟩; rw [show L _ = a*b+a*c+b*c-2*a*b*c from h.2.2.1]
  norm_num [a,b,c]
