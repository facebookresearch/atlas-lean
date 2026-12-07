/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TimeSeries.ReflectedWalk
public meta import MathlibExt.Probability.TimeSeries.ReflectedWalk
public meta import Mathlib.Tactic

open MeasureTheory ProbabilityTheory ProbabilityTheory.ReflectedWalk

#guard endpoint ([] : List ℤ) == 0
#guard prefixMax ([] : List ℤ) == 0
#guard endpoint ([-3, -1] : List ℤ) == 0
#guard prefixMax ([-3, -1] : List ℤ) == 0

-- Without a common law, constant (hence independent) increments in this order
-- already distinguish the reflected endpoint from the forward maximum.
#guard endpoint ([-1, 1] : List ℤ) == 1
#guard prefixMax ([-1, 1] : List ℤ) == 0
#guard prefixMax ([1, -1] : List ℤ) == 1
#guard prefixMax ([2, -4, 1] : List ℤ) == 2

example (zs : List ℤ) : endpoint zs = prefixMax zs.reverse :=
  endpoint_eq_prefixMax_reverse zs

example {s zs : List ℤ} (h : s <+: zs) : s.sum ≤ prefixMax zs :=
  sum_le_prefixMax_of_prefix h

example (zs : List ℤ) : ∃ s, s <+: zs ∧ s.sum = prefixMax zs :=
  exists_prefix_sum_eq_prefixMax zs

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (Z : Fin n → Ω → ℝ) (hIndep : iIndepFun Z μ)
    (hLaw : ∀ i j, IdentDistrib (Z i) (Z j) μ μ) :
    IdentDistrib (fun ω => endpoint (List.ofFn (fun i => Z i ω)))
      (fun ω => prefixMax (List.ofFn (fun i => Z i ω))) μ μ :=
  identDistrib_endpoint_prefixMax Z hIndep hLaw

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Fin 0 → Ω → ℝ) (hIndep : iIndepFun Z μ) :
    IdentDistrib (fun _ : Ω => endpoint ([] : List ℝ))
      (fun _ : Ω => prefixMax ([] : List ℝ)) μ μ := by
  have hLaw : ∀ i j, IdentDistrib (Z i) (Z j) μ μ := fun i => Fin.elim0 i
  simpa using identDistrib_endpoint_prefixMax Z hIndep hLaw
