/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ProductGibbsIdentifiability

/-! # Tests for finite product Gibbs identifiability -/

@[expose] public section

open Finset Real

-- Scores that differ by a site-specific offset give exactly the same product probabilities.
example (f : Fin 2 → Bool → ℝ) (c : Fin 2 → ℝ) (z : Fin 2 → Bool) :
    ∏ l, softmax (fun x => f l x + c l) (z l) = ∏ l, softmax (f l) (z l) := by
  apply ((prod_softmax_eq_iff_sub_eq (fun l x => f l x + c l) f false).2 ?_) z
  intro l x
  ring

-- Changing a single contrast cannot preserve the whole joint law.
example : ¬ ∀ z : Unit → Bool,
    ∏ l : Unit, softmax (fun x : Bool => if x then (1 : ℝ) else 0) (z l) =
      ∏ l : Unit, softmax (fun _ : Bool => (0 : ℝ)) (z l) := by
  intro h
  have he := (prod_softmax_eq_iff_sub_eq (fun (_ : Unit) (x : Bool) => if x then 1 else 0)
    (fun (_ : Unit) (_ : Bool) => 0) false).1 h () true
  norm_num at he
