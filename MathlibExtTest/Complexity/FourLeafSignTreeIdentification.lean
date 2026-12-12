/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourLeafSignTreeIdentification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (a : Fin 5 → ℝ) (pos : ∀ i,0<a i) (upper : ∀ i,a i≤1) (hi : a 4<1) :
    let W := fun x : BoolCube 5 => ∏ i,(1+a i*cubeVal (x i))/2
    let leaf := fun (x : BoolCube 5) (i : Fin 4) => cubeVal (x i.castSucc)*
      (if i.val<2 then 1 else cubeVal (x 4))
    let c := fun i j => ∑ x,W x*(leaf x i*leaf x j)
    c 0 3*c 1 2<c 0 1*c 2 3 := by
  intro W leaf c; obtain ⟨_,_,e,lt,_,_⟩ := four_leaf_sign_tree_identification a pos upper hi
  exact e ▸ lt
