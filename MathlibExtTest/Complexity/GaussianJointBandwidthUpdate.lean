/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianJointBandwidthUpdate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (x w : I → ℝ)
    (p m : J → ℝ) (v : ℝ) (pw : ∀ i,0<w i) (pp : ∀ j,0<p j) (sumw : (∑ i,w i)=1) (pv : 0<v) :
    let K := fun (c : J → ℝ) (s : ℝ) i j => p j*exp (-((x i-c j)^2)/(2*s)-log s/2)
    let F := fun c s i => ∑ j,K c s i j
    let R := fun i j => K m v i j/F m v i
    let b := fun j => (∑ i,w i*R i j*x i)/(∑ i,w i*R i j)
    let s := ∑ i,∑ j,w i*R i j*(x i-b j)^2
    0<s → s≠v → (∑ i,w i*log (F m v i))<∑ i,w i*log (F b s i) := by
  intro K F R b s ps moved
  obtain ⟨_,mono,eq⟩ := gaussian_joint_bandwidth_update x w p m v pw pp sumw pv ps
  exact lt_of_le_of_ne mono (fun h => moved (eq.mp h.symm).2)
