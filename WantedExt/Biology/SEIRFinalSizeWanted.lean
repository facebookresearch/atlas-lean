/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SEIR
public import MathlibExt.Analysis.SpecialFunctions.LambertWPrincipalBranch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.SEIRFinalSizeWanted

open Filter
open scoped Topology
open MathlibExt.Biology.Epidemiology.SEIR

/-- **Lambert-W solution of the normalized SEIR final-size relation.** For positive rates,
nonnegative initial compartments summing to one, positive initial susceptibility and a
positive exposed-plus-infectious seed, the logarithmic conservation identity holds on
nonnegative times. If the compartments converge with exposed and infectious limits zero,
the susceptible and removed limits satisfy the final-size equation and the explicit formulas
below in terms of the principal real Lambert-W branch `MetaMathlibExt.lambertW`.
The susceptible limit is strictly positive. The latent-transition rate `σ` is the source's `α`.

The final-size relation and convergence prerequisites are supplied by
`IsSolution.final_size` and `IsSolution.tendsto_final_size`. The seed condition selects the
principal branch; no branch-membership hypothesis is imposed.

Source: K. Linka, M. Peirlinck and E. Kuhl, "The reproduction number of COVID-19 and its
correlation with public health interventions", Computational Mechanics (2020), Appendix,
equations (5)–(17), https://doi.org/10.1007/s00466-020-01880-8. -/
public theorem_wanted final_size_lambertW (β σ γ : ℝ) (S E I R : ℝ → ℝ)
    (hsol : IsSolution β σ γ 1 S E I R) (hβ : 0 < β) (hσ : 0 < σ) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hE₀ : 0 ≤ E 0) (hI₀ : 0 ≤ I 0) (hR₀ : 0 ≤ R 0)
    (htotal : S 0 + E 0 + I 0 + R 0 = 1) (hseed : 0 < E 0 + I 0)
    (Sinf Rinf : ℝ) (hSinf : Tendsto S atTop (𝓝 Sinf))
    (hEinf : Tendsto E atTop (𝓝 0)) (hIinf : Tendsto I atTop (𝓝 0))
    (hRinf : Tendsto R atTop (𝓝 Rinf)) :
    let R₀ := β / γ
    let x := -S 0 * R₀ * Real.exp (-R₀ * (1 - R 0))
    (∀ t : ℝ, 0 ≤ t → Real.log (S t / S 0) = -R₀ * (R t - R 0)) ∧
      Rinf = 1 - Sinf ∧
      Sinf = S 0 * Real.exp (-R₀ * (1 - Sinf - R 0)) ∧
      Sinf = -(1 / R₀) * MetaMathlibExt.lambertW x ∧
      Rinf = 1 + (1 / R₀) * MetaMathlibExt.lambertW x ∧
      0 < Sinf

end WantedExt.Biology.SEIRFinalSizeWanted
