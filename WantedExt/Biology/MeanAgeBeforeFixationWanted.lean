/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mean age before fixation of a neutral allele under recurrent mutation
-/

@[expose] public section

namespace WantedExt.Biology.MeanAgeBeforeFixationWanted

open Filter Set
open scoped Topology

/-- **Mean age before fixation under recurrent mutation.** For `N_e > 0`, `v ≥ 0` and
`k = 4 * N_e * v < 1`, use the drift `b(p) = -v*p` and per-generation variance
`a(p) = p*(1-p)/(2*N_e)`. The existing Dirichlet Green function `Φ` specializes to
`2*u(min p z)*(1-u(max p z))/((1-k)*a(z)*(1-z)^(-k))`, where
`u(p) = 1-(1-p)^(1-k)` and the scale density on `(0,1)` is `(1-p)^(-k)`.
For `x ∈ (0,1)`, the right-sided limit of `F(p)/Φ(p,x)`, with
`F(p) = ∫₀¹ Φ(p,z)*Φ(z,x) dz`, is the integral expression below, in generations.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equation (10), p. 140; model and Green function in equations (2)–(8),
pp. 138–139, https://doi.org/10.1017/S0016672300014750.
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency along
a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604, equations (4), (5),
(8), (11)–(12), (15)–(16), pp. 1602–1603, https://doi.org/10.1073/pnas.72.4.1602. -/
public theorem_wanted tendsto_meanAgeBeforeFixation_zero (N_e v x : ℝ)
    (hN_e : 0 < N_e) (hv : 0 ≤ v) (hk : 4 * N_e * v < 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    let k := 4 * N_e * v
    let b := fun p : ℝ => -v * p
    let a := fun p : ℝ => p * (1 - p) / (2 * N_e)
    let u := fun p : ℝ => 1 - (1 - p) ^ (1 - k)
    let Φ := MathlibExt.Biology.PopulationGenetics.Diffusion.greenFunction b a
    let F := fun p : ℝ => ∫ z in (0 : ℝ)..1, Φ p z * Φ z x
    Tendsto (fun p : ℝ => F p / Φ p x) (𝓝[>] 0)
      (𝓝 (4 * N_e / (1 - k) *
        ((∫ ξ in (0 : ℝ)..x, u ξ / ξ) +
          u x / (1 - x) ^ (1 - k) *
            ∫ ξ in x..1, (1 - ξ) ^ (1 - k) / ξ)))

end WantedExt.Biology.MeanAgeBeforeFixationWanted
