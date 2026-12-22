/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomMonotoneDnfJointAcceptance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example (A B : Finset (Fin 2)) (ha : A.card=1) (hb : B.card=1) (hd : Disjoint A B) :
    let D := fun (U : Finset (Fin 2)) => univ.filter fun v : Fin 1 → Fin 1 → Fin 2 =>
      ∃ j,∀ i,v j i∈U
    ((D A ∩ D B).card:ℝ)/2=0 := by
  simpa [ha,hb,disjoint_iff_inter_eq_empty.mp hd] using
    (random_monotone_dnf_joint_acceptance 2 1 1 (by decide) A B).2.2.1
