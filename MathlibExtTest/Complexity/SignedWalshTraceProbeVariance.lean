/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedWalshTraceProbeVariance
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {m n : ℕ} (x : Fin m → BoolCube n) (distinct : Function.Injective x)
    (d : Fin m → ℝ) (a : Fin m × Fin m → ℝ) :
    let E := univ.filter (fun e : Fin m × Fin m => e.1<e.2)
    let v := fun (z : BoolCube m) S i => cubeVal (z i)*cubeChi n S (x i)
    ∀ z, (∑ S : Finset (Fin n), ((∑ i,d i*v z S i^2)+
      2*∑ e∈E,a e*v z S e.1*v z S e.2))/(univ : Finset (Finset (Fin n))).card = ∑ i,d i := by
  apply (signed_walsh_trace_probe_variance x univ univ_nonempty d a).2.2.mpr
  intro e he; right; have lt : e.1<e.2 := (mem_filter.mp he).2
  change (∑ S,cubeChi n S (x e.1)*cubeChi n S (x e.2))/_=0
  rw [sum_cubeChi_apply_mul_cubeChi_apply_eq_ite,ite_eq_right (distinct.ne lt.ne),zero_div]
