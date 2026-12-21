/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomSignEdgeCountCovariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open BooleanCube

example {n : ℕ} (A B : Finset (Finset (Fin n))) (ha : ∀ S ∈ A,S.card=2)
    (hb : ∀ S ∈ B,S.card=2) (hd : Disjoint A B) :
    let N := fun (F : Finset (Finset (Fin n))) (x : BoolCube n) =>
      ((F.filter fun S => cubeChi n S x= -1).card:ℝ)
    (𝔼 x,(N A x-A.card/2)*(N B x-B.card/2))=0 := by
  simpa [Finset.disjoint_iff_inter_eq_empty.mp hd] using
    (random_sign_edge_count_covariance A B ha hb).2.2.1
