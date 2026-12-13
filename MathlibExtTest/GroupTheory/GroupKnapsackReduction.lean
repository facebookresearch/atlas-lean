/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupKnapsackReduction

open GroupKnapsack

-- The split witnesses encode a negative exponent followed by a positive one,
-- with no commutativity hypothesis on the group.
example {G : Type*} [Group G] (g h : G) :
    IntSolvable (Fin.cases g (fun _ : Fin 1 => h)) (g⁻¹ * h) := by
  apply (intSolvable_iff_split _ _).2
  refine ⟨Fin.cases 0 (fun _ => 1), Fin.cases 1 (fun _ => 0), ?_⟩
  simp [List.ofFn_succ]

example {G : Type*} [Group G] (target : G)
    (hs : IntSolvable (n := 0) (fun _ => (1 : G)) target) : target = 1 := by
  obtain ⟨_, _, hpq⟩ := (intSolvable_iff_split _ _).1 hs
  simpa only [List.ofFn_zero, List.prod_nil] using hpq.symm
