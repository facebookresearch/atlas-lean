/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Separations.CountercurrentBalance
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Tactic.Linarith
public import Domains.Chemistry.Kremser

set_option autoImplicit false

namespace WantedExt.Chemistry.KremserWanted

open scoped Topology

/-- With solute-free entering liquid, the outgoing liquid solute flow is the
loss of solute flow from the gas, by the external component balance. -/
private theorem absorbed_component_flow (N : ℕ) (hN : 0 < N) (L V : ℝ)
    (hL : 0 < L) (hV : 0 < V) (x y : ℕ → ℝ) (hzero : x 0 = 0)
    (hstage : ∀ k < N, L * x k + V * y (k + 2) =
      L * x (k + 1) + V * y (k + 1)) :
    L * x N = V * y (N + 1) - V * y 1 := by
  have h := Domains.Chemistry.Separations.CountercurrentBalance.external_component_balance
    N hN (fun _ => L) (fun _ => V) x y (fun _ _ => hL) (fun _ _ => hV) hstage
  simp only [hzero, mul_zero, zero_add] at h
  linarith only [h]

end WantedExt.Chemistry.KremserWanted
