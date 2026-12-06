/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

/-!
# The multi-resource chemostat system

`n` consumer types with traits `x₁, …, xₙ` in a trait space `E` share `r` resources. Consumer `i`
has density `uᵢ` and death rate `d(xᵢ)`, resource `k` has concentration `R_k` and inflow
concentration `g_k`, and `η_k(x)` is the efficiency with which a consumer of trait `x` uses
resource `k`. This module defines the chemostat vector field, the system (2.11) of Champagnat,
Jabin and Méléard, and the resource concentrations at which the resource equations vanish.
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultiResourceChemostat

/-- The multi-resource chemostat vector field at the state `z = (u, R)` of consumer densities
`u : Fin n → ℝ` and resource concentrations `R : Fin r → ℝ`: its consumer components are
`uᵢ (-d(xᵢ) + ∑_k η_k(xᵢ) R_k)` and its resource components are
`g_k - R_k (1 + ∑_j η_k(xⱼ) uⱼ)`. -/
noncomputable def vectorField {E : Type*} {n r : ℕ} (d : E → ℝ)
    (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (z : (Fin n → ℝ) × (Fin r → ℝ)) : (Fin n → ℝ) × (Fin r → ℝ) :=
  (fun i => z.1 i * (-d (x i) + ∑ k, η k (x i) * z.2 k),
    fun k => g k - z.2 k * (1 + ∑ j, η k (x j) * z.1 j))

/-- The resource concentration `g_k / (1 + ∑_j η_k(xⱼ) uⱼ)` for consumer densities `u`. -/
noncomputable def equilibriumResources {E : Type*} {n r : ℕ}
    (η : Fin r → E → ℝ) (g : Fin r → ℝ) (x : Fin n → E)
    (u : Fin n → ℝ) (k : Fin r) : ℝ :=
  g k / (1 + ∑ j, η k (x j) * u j)

end Domains.Biology.Ecology.MultiResourceChemostat
