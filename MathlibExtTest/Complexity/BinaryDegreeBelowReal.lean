/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinaryDegreeBelowReal

open BooleanCube Finset
open scoped BigOperators

-- A sign function of real degree at most one has no quadratic binary coefficient.
example (f : BoolCube 2 → Bool) (low : MultilinearDegreeLE 2 (fun x => cubeVal (f x)) 1) :
    (∑ T ∈ (univ : Finset (Fin 2)).powerset, if f (fun i => decide (i ∉ T)) then
      (1 : ZMod 2) else 0) = 0 := binary_degree_le_real_degree f low univ (by decide)

-- Agreement on the fixed query set identifies a degree-one target exactly.
example {n : ℕ} (f g : BoolCube n → Bool)
    (df : MultilinearDegreeLE n (fun x => cubeVal (f x)) 1)
    (dg : MultilinearDegreeLE n (fun x => cubeVal (g x)) 1)
    (h : ∀ T : Finset (Fin n), T.card ≤ 1 →
      f (fun i => decide (i ∉ T)) = g (fun i => decide (i ∉ T))) : f = g :=
  low_weight_queries_determine f g df dg h
