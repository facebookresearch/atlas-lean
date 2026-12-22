/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelectorDepthTomography
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example (u : ℝ) (z : Fin 3 → Set.Icc (-1 : ℝ) 1) (inj : Function.Injective z) :
    let a := BinaryTree.node () .nil (.node () .nil .nil)
    let b := BinaryTree.node () (.node () .nil .nil) .nil
    let F : BinaryTree Unit → ℝ → ℝ := BinaryTree.rec (fun _ => 1)
      (fun _ _ _ l r t => (1+t)/4*l t+(1+t)/4*r t)
    a≠b ∧ F a u=F b u := by
  intro a b F
  have h := selector_depth_tomography a b 2 (by decide) (by decide) z inj
  refine ⟨by decide,h.2 (h.1.mp (fun i => ?_)) u⟩
  change _ * 1+_*(_*1+_*1)=_*(_*1+_*1)+_*1; ring
