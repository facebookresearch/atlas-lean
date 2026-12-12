/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SaturatedPairwiseDesign
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {n : ℕ} (x : Fin (n+1) → Fin n → Bool) (p : Fin n → ℝ)
    (hp : ∀ i,p i∈Set.Ioo (0:ℝ) 1) (w v : Fin (n+1) → ℝ) :
    let X := fun a i => if x a i then (1:ℝ) else 0
    let ok := fun w : Fin (n+1) → ℝ => (∀ a,0<w a) ∧ (∑ a,w a)=1 ∧
      (∀ j,(∑ a,w a*X a j)=p j) ∧ ∀ i j,i≠j → (∑ a,w a*(X a i*X a j))=p i*p j
    ok w → ok v → w=v := by
  intro X ok hw hv
  have h := (saturated_pairwise_design x p hp).1
  funext a; exact (((h w).mp hw).2 a).trans (((h v).mp hv).2 a).symm
