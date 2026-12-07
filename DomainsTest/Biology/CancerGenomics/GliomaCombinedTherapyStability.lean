/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GliomaCombinedTherapyStability
public import DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapy
import Mathlib.Tactic.NormNum

/-! Tests for the local asymptotic stability of the glioma-free equilibrium: the parameter set
`P₁` of the main glioma test module, whose 34 rates are pairwise distinct and satisfy the four
stability conditions, has a Lyapunov stable and attracting glioma-free equilibrium
`E₀ = (0, 0, 0, 0, 0, 3 / 2, 5 / 2)`. -/

@[expose] public section

open Domains.Biology.CancerGenomics.GliomaCombinedTherapy Filter
open DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapy
open scoped Topology

namespace DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapyStability

/-- For `P₁`, the glioma-free equilibrium is Lyapunov stable and attracts every forward solution
starting close enough to it. -/
example : (∀ ε > 0, ∃ η > 0, ∀ x : ℝ → Fin 7 → ℝ, P₁.IsSolution x →
      ‖x 0 - P₁.gliomaFree‖ < η → ∀ t, 0 ≤ t → ‖x t - P₁.gliomaFree‖ < ε) ∧
    ∃ η > 0, ∀ x : ℝ → Fin 7 → ℝ, P₁.IsSolution x → ‖x 0 - P₁.gliomaFree‖ < η →
      Tendsto x atTop (𝓝 P₁.gliomaFree) :=
  P₁.gliomaFree_locallyAsymptoticallyStable (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [P₁])
    (by norm_num [P₁]) (by norm_num [P₁]) (by norm_num [Params.d₅, Params.y₀, P₁])
    (by norm_num [Params.d₁, Params.q₀, Params.y₀, P₁])
    (by norm_num [Params.d₂, Params.q₀, Params.y₀, P₁]) (by norm_num [P₁])
    (by norm_num [Params.y₀, P₁])

/-- The glioma-free equilibrium of `P₁`. -/
example : P₁.gliomaFree = ![0, 0, 0, 0, 0, 3 / 2, 5 / 2] := by
  norm_num [Params.gliomaFree, Params.q₀, Params.y₀, P₁]

end DomainsTest.Biology.CancerGenomics.GliomaCombinedTherapyStability
