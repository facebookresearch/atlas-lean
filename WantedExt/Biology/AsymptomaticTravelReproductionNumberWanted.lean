/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace WantedExt.Biology.AsymptomaticTravelReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The new-infection matrix for susceptible population `S` and fixed population size `N`,
in infected coordinates `(L, I_t, I_nt, I_a)`. New infections enter `L` at rate
`β (I_t + I_nt + rβ I_a) S / N`; the disease-free equilibrium has `S = N`. -/
noncomputable def infectionMatrix (β rβ S N : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, β * S / N, β * S / N, rβ * β * S / N;
     0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The transfer matrix in coordinates `(L, I_t, I_nt, I_a)`. Latent cases progress at rate
`ε`, a fraction `pA` become asymptomatic, and a fraction `pT` of symptomatic cases may travel.
All three infectious classes recover at rate `μ`; there are no vital dynamics. -/
def transitionMatrix (ε μ pA pT : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![ε, 0, 0, 0;
     -((1 - pA) * pT * ε), μ, 0, 0;
     -((1 - pA) * (1 - pT) * ε), 0, μ, 0;
     -(pA * ε), 0, 0, μ]

/-- The basic reproduction number of the within-city influenza model is
`R₀ = (β / μ) (1 - pA + rβ pA)`, independently of the latent progression rate `ε` and the
fraction `pT` of symptomatic cases allowed to travel. Here `R₀` is the spectral radius of
`F V⁻¹` at the disease-free equilibrium `S = N`.

The parameter domain has a positive fixed population size, nonnegative transmission, and
fractions and relative asymptomatic infectiousness in `[0, 1]`. Positive progression and recovery
rates express finite positive latent and infectious periods and ensure that `V` is invertible.

Source: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron and A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and containment
interventions", PLoS Medicine 4(1) (2007), e13, Methods, "The Model" and
"Reproductive Number R0", https://doi.org/10.1371/journal.pmed.0040013. -/
theorem_wanted R0_eq (β ε μ pA pT rβ N : ℝ) (hN : 0 < N)
    (hβ : 0 ≤ β) (hε : 0 < ε) (hμ : 0 < μ)
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hpT : pT ∈ Set.Icc (0 : ℝ) 1)
    (hrβ : rβ ∈ Set.Icc (0 : ℝ) 1) :
    R0 (infectionMatrix β rβ N N) (transitionMatrix ε μ pA pT) =
      β / μ * (1 - pA + rβ * pA)

end WantedExt.Biology.AsymptomaticTravelReproductionNumberWanted
