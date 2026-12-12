/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.MediaCoverageNetworkSIS

/-!
# Tests for the heterogeneous mean-field SIS model with media coverage

Witnesses for the definitions of `Domains.Biology.Epidemiology.MediaCoverageNetworkSIS` for a
network in which every node has degree `1` (`n = 1`, `p = (1)`), with `β = 2`, `μ = a = ω = λ = 1`,
no baseline coverage and `N = 1`:

* `⟨k⟩ = ⟨k²⟩ = 1` and `R₀ = β ⟨k²⟩ / (μ ⟨k⟩) = 2`;
* the infected fraction `1 / 2` with no media is an equilibrium of the infection equation, as
  `1 - μ / β = 1 / 2`;
* the disease-free equilibrium is `(0, 0)`.
-/

open Finset

namespace DomainsTest.Biology.Epidemiology.MediaCoverageNetworkSIS

open Domains.Biology.Epidemiology.MediaCoverageNetworkSIS

/-- Every node has degree `1`; `β = 2`, `μ = a = ω = λ = 1`, `m₀ = 0`, `N = 1`. -/
def P1 : Params 1 where
  p := fun _ => 1
  β := 2
  μ := 1
  a := 1
  ω := 1
  lam := 1
  m₀ := 0
  N := 1
  p_nonneg := fun _ => zero_le_one
  sum_p := by simp
  β_pos := two_pos
  μ_pos := one_pos
  a_pos := one_pos
  ω_pos := one_pos
  lam_pos := one_pos
  m₀_nonneg := le_rfl
  N_pos := one_pos

example : meanDeg P1.p = 1 := by simp [meanDeg, P1, deg]

example : secondMoment P1.p = 1 := by simp [secondMoment, P1, deg]

example : P1.R0 = 2 := by
  have h : meanDeg (fun _ : Fin 1 => (1 : ℝ)) = 1 := by simp [meanDeg, deg]
  simp [Params.R0, R0Formula, P1, h, deg]

example : (P1.field (fun _ => 1 / 2, 0)).1 0 = 0 := by
  simp [Params.field, Params.Θ, Params.mediaFactor, P1, meanDeg, deg]
  norm_num

example : P1.E₀ = (0, 0) := by simp [Params.E₀, P1]

end DomainsTest.Biology.Epidemiology.MediaCoverageNetworkSIS
