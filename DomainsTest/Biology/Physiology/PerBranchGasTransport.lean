/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.PerBranchGasTransport

/-!
# Tests for per-branch gas transport in a symmetric lung tree

The model's geometry and velocity scalings, the acinar geometry of the last conductive
generation, the branch-equation predicate, and a constant pressure field that satisfies the
conductive equation.
-/

namespace Domains.Biology.Physiology.PerBranchGasTransport

variable (G H : ℕ) (l₀ r₀ h D k Dwater σwater τ : ℝ) (u₀ : ℝ → ℝ)
  (Pblood : Fin (H + 1) → ℝ → ℝ → ℝ)

example : (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).acinarLength =
    (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).conductiveLength
      ⟨G, Nat.lt_succ_self G⟩ := rfl

example : (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).exchangeCoefficient =
    (2 * k / (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).acinarRadius) *
      (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).membranePermeability := rfl

example (i : Fin (H + 1)) (t : ℝ) :
    (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).acinarVelocity i t =
      (perBranchTransport G H l₀ r₀ h D k Dwater σwater τ u₀ Pblood).initialAcinarVelocity t /
        (2 : ℝ) ^ (i : ℕ) := rfl

-- Generation 2 of a tree with `l₀ = 1` and `h = 1/2` has length `1/4`.
example : (perBranchTransport 2 0 1 1 (1 / 2) 1 1 1 1 1 (fun _ => 1)
    (fun _ _ _ => 0)).conductiveLength 2 = 1 / 4 := by
  norm_num [perBranchTransport]

-- A constant pressure field satisfies the conductive branch equation for any velocity.
example (l c : ℝ) (u : ℝ → ℝ) : SatisfiesBranchEquation l D u (fun _ _ => 0) (fun _ _ => c) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ _ _ =>
    ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _,
      by ring⟩⟩

end Domains.Biology.Physiology.PerBranchGasTransport
