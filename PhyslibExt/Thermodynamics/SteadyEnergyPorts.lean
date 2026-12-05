/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Thermodynamics.ExergyAndLosses

import Mathlib.Algebra.BigOperators.Fin

/-!
# Steady first-law residual for one inlet and two outlets

## i. Overview

Evaluate the finite port sums in the steady open-system first-law residual for one heat
input, no shaft work, one inlet and two outlets. Each stream carries a mass flow and a
specific stream energy. The arithmetic holds for arbitrary real inputs and does not assume
the residual is zero.

## ii. Key results

- `energyResidual_single_inlet_two_outlets` evaluates the residual in scalar form.

## iii. Table of contents

- A. Steady port residual

## iv. References

- `PhyslibExt.Thermodynamics.ExergyAndLosses`, `energyResidual`: the finite-port residual
  and input/output sign conventions specialized here.
-/

namespace ExergyAndLosses

/-! ## A. Steady port residual -/

/-- **Steady residual with one inlet and two outlets.** With a single heat input `Q` and
zero shaft work, inlet mass flow and specific stream energy `mi` and `θi`, and outlet pairs
`(m₀, θ₀)` and `(m₁, θ₁)` indexed by `0` and `1`, the steady first-law residual is
`Q + mi * θi - (m₀ * θ₀ + m₁ * θ₁)`. The equality holds for all real inputs and imposes
no balance or sign assumption. -/
public lemma energyResidual_single_inlet_two_outlets (Q mi θi m₀ m₁ θ₀ θ₁ : ℝ) :
    energyResidual (fun _ : Fin 1 => Q) 0 (fun _ : Fin 1 => mi) (fun _ : Fin 1 => θi)
      (fun i : Fin 2 => if i = 0 then m₀ else m₁) (fun i : Fin 2 => if i = 0 then θ₀ else θ₁) =
      Q + mi * θi - (m₀ * θ₀ + m₁ * θ₁) := by
  simp only [energyResidual, ProcessPorts.workOut, neg_zero, sub_zero, Fin.sum_univ_one,
    Fin.sum_univ_two, ite_true, ite_eq_right one_ne_zero]

end ExergyAndLosses
