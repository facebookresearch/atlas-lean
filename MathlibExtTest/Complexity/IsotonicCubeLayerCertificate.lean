/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.IsotonicCubeLayerCertificate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (y : BoolCube n → ℝ) (b : ℝ) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    let H := fun (i : Fin n) (x : BoolCube n) =>
      if i.val < (univ.filter fun j => x j).card then (1:ℝ) else 0
    let F := fun a (w : Fin n → ℝ) x => a+∑ i,w i*H i x
    (∀ a w,(∀ i,0≤w i) → (∑ x,(F b d x-y x)^2)≤∑ x,(F a w x-y x)^2) →
      (∑ x,F b d x)=∑ x,y x := by
  intro H F best
  have eq := ((isotonic_cube_layer_certificate y b d hd).1.mp best).1
  change (∑ x,(F b d x-y x))=0 at eq
  simpa only [sum_sub_distrib,sub_eq_zero] using eq
