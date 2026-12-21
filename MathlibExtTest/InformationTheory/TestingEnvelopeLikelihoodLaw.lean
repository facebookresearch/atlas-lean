/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TestingEnvelopeLikelihoodLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open InformationTheory Finset

-- A fair reference bit and a biased alternative give a kink at likelihood ratio 3/2.
-- The slope drop is 1/2, but the alternative mass at the same kink is 3/4.
example : let B := fun s : ℝ => min (3/4) (s/2) + min (1/4) (s/2)
    derivWithin B (Set.Iic (3/2)) (3/2) - derivWithin B (Set.Ici (3/2)) (3/2) = 1/2 ∧
      (3/2)*(derivWithin B (Set.Iic (3/2)) (3/2) - derivWithin B (Set.Ici (3/2)) (3/2)) = 3/4 := by
  intro B
  let p := fun b : Bool => if b then (3/4:ℝ) else 1/4
  let q := fun _ : Bool => (1/2:ℝ)
  have h := (testing_envelope_likelihood_law p q (by intro b;norm_num [q]) (3/2)).2.2.2
  have eq : (fun s : ℝ => ∑ b,min (p b) (s*q b)) = B := by
    funext s;simp [B,p,q,div_eq_mul_inv,add_comm]
  change _ ∧ _ at h
  rw [eq] at h
  norm_num [Fintype.sum_bool,p,q] at h
  exact h
