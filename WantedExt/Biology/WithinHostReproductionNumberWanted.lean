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

namespace WantedExt.Biology.WithinHostReproductionNumberWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- The acute-infection vector field on nonnegative states `(T, I₁, I₂, V)`, with
no target-cell proliferation or natural death and with virion absorption on infection. -/
noncomputable def field (β k δ p c : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-β * x 3 * x 0, β * x 3 * x 0 - k * x 1,
    k * x 1 - δ * x 2, p * x 2 - c * x 3 - β * x 3 * x 0]

/-- **New-infection matrix at the infection-free state.** The new-infection matrix of the
next-generation method for `field`, at the infection-free state `(T₀, 0, 0, 0)`, in infected
coordinates `(I₁, I₂, V)`: the derivative there of the new-infection rate `β * V * T`, which
enters `I₁`. Its only nonzero entry is `β * T₀`, in row `I₁` and column `V`. -/
noncomputable def newInfections (β T₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, β * T₀; 0, 0, 0; 0, 0, 0]

/-- **Transfer matrix at the infection-free state.** The transfer matrix of the next-generation
method for `field`, at the infection-free state `(T₀, 0, 0, 0)`, in infected coordinates
`(I₁, I₂, V)`, so that the infected equations of `field` linearized there read
`newInfections β T₀ - transfers β k δ p c T₀`. Its rows are `(k, 0, 0)`, `(-k, δ, 0)` and
`(0, -p, c + β * T₀)`: virion production is a transfer, and free virions are removed at rate
`c + β * T₀`. -/
noncomputable def transfers (β k δ p c T₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k, 0, 0; -k, δ, 0; 0, -p, c + β * T₀]

/-- The full Jacobian at `(T₀, 0, 0, 0)` in coordinates `(T, I₁, I₂, V)`. -/
noncomputable def jacobian (β k δ p c T₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -β * T₀;
     0, -k, 0, β * T₀;
     0, k, -δ, 0;
     0, 0, p, -(c + β * T₀)]

/-- **Within-host reproduction number with an eclipse phase and virion absorption.**
For positive infection, eclipse exit, productive-cell death, virion production and clearance
rates and nonnegative `T₀`, the infection-free state is an equilibrium with Jacobian
`jacobian β k δ p c T₀`. Its cell-based next-generation reproduction number is
`p * β * T₀ / (δ * (c + β * T₀))`; the eclipse rate cancels because eclipse-phase cells
have no death term. The full linearization has a positive real eigenvalue exactly when
this reproduction number exceeds one. Blocking production with effectiveness `ε ∈ [0, 1]`
multiplies it by `1 - ε`, including complete blockade and `T₀ = 0`.

The infected subsystem is `newInfections β T₀ - transfers β k δ p c T₀`;
its complex spectral growth criterion is the specialization of
`NextGenerationMatrix.exists_re_pos_iff_one_lt_R0`. The positive real eigenvalue clause
below also records the real growth mode for this model. The target-cell direction is neutral.

Source: A. Gonçalves et al., "Timing of antiviral treatment initiation is critical to reduce
SARS-CoV-2 viral load", CPT: Pharmacometrics & Systems Pharmacology 9 (2020), Methods,
"Model" (Eqs. 1–2) and "Predicting the effects of treatment",
https://doi.org/10.1002/psp4.12543. -/
theorem_wanted reproductionNumber_eq_and_growth_iff
    (β k δ p c T₀ : ℝ) (hβ : 0 < β) (hk : 0 < k) (hδ : 0 < δ)
    (hp : 0 < p) (hc : 0 < c) (hT₀ : 0 ≤ T₀) :
    field β k δ p c ![T₀, 0, 0, 0] = 0 ∧
    HasFDerivAt (field β k δ p c)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jacobian β k δ p c T₀)))
      ![T₀, 0, 0, 0] ∧
    R0 (newInfections β T₀) (transfers β k δ p c T₀) =
      p * β * T₀ / (δ * (c + β * T₀)) ∧
    ((∃ r : ℝ, 0 < r ∧
      (r : ℂ) ∈ spectrum ℂ ((jacobian β k δ p c T₀).map (algebraMap ℝ ℂ))) ↔
      1 < R0 (newInfections β T₀) (transfers β k δ p c T₀)) ∧
    ∀ ε : ℝ, ε ∈ Set.Icc 0 1 →
      R0 (newInfections β T₀) (transfers β k δ ((1 - ε) * p) c T₀) =
        (1 - ε) * R0 (newInfections β T₀) (transfers β k δ p c T₀)

end WantedExt.Biology.WithinHostReproductionNumberWanted
