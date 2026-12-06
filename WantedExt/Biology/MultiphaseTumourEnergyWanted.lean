/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
public import Domains.Biology.CancerGenomics.TwoPhaseSharpInterface

@[expose] public section

namespace WantedExt.Biology.MultiphaseTumourEnergyWanted

open MeasureTheory MetaMathlibExt
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open scoped ContDiff

/-- Smooth fourth-order phase and species mobilities, allowing coupling between spatial
directions, as in Garcke–Lam–Nürnberg–Sitka, arXiv:1701.06656v1, Section 2.6. -/
structure TensorMobilities (L M d : ℕ) where
  C : (Fin L → ℝ) → (Fin M → ℝ) → Fin L → Fin d → Fin L → Fin d → ℝ
  D : (Fin L → ℝ) → (Fin M → ℝ) → Fin M → Fin d → Fin M → Fin d → ℝ
  contDiff_C : ∀ i k j n,
    ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => C z.1 z.2 i k j n
  contDiff_D : ∀ m k l n,
    ContDiff ℝ ∞ fun z : (Fin L → ℝ) × (Fin M → ℝ) => D z.1 z.2 m k l n

/-- The phase flux `(C ∇(Pμ))ᵢₖ = ∑ j, ∑ n, Cᵢₖⱼₙ ∂ₙ(Pμ)ⱼ`. -/
noncomputable def tensorPhaseFlux {L M d : ℕ} (R : TensorMobilities L M d)
    (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : Fin L → Fin d → ℝ :=
  fun i k => ∑ j, ∑ n,
    R.C (X.φ t x) (X.σ t x) i k j n * spatialGrad (projChemPot X t) x j n

/-- The species flux `(D ∇N_σ)ₘₖ = ∑ l, ∑ n, Dₘₖₗₙ ∂ₙ(N_σ)ₗ`. -/
noncomputable def tensorSpeciesFlux {L M d : ℕ} (P : Model L M d)
    (R : TensorMobilities L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin M → Fin d → ℝ :=
  fun m k => ∑ l, ∑ n,
    R.D (X.φ t x) (X.σ t x) m k l n * spatialGrad (speciesPot P X t) x l n

/-- Smooth fields satisfying the simplex constraint and system (2.35), with both transport
equations using fourth-order mobilities. The matrix mobilities in `P` are unused. -/
structure IsTensorSmoothSolution {L M d : ℕ} (P : Model L M d)
    (R : TensorMobilities L M d) (X : State L M d) (I : Set ℝ)
    (Ω : Set (Fin d → ℝ)) : Prop where
  contDiff_v : ∀ k, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.v q.1 q.2 k
  contDiff_p : ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.p q.1 q.2
  contDiff_φ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.φ q.1 q.2 i
  contDiff_μ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.μ q.1 q.2 i
  contDiff_σ : ∀ m, ContDiff ℝ ∞ fun q : ℝ × (Fin d → ℝ) => X.σ q.1 q.2 m
  sum_φ : ∀ t ∈ I, ∀ x ∈ Ω, ∑ i, X.φ t x i = 1
  div_v : ∀ t ∈ I, ∀ x ∈ Ω,
    spatialDiv (X.v t) x = ∑ i, P.U (X.φ t x) (X.σ t x) i
  darcy : ∀ t ∈ I, ∀ x ∈ Ω, ∀ k,
    X.v t x k = -P.K * partialDeriv (X.p t) k x +
      P.K * ∑ i, spatialGrad (X.φ t) x i k *
        (X.μ t x i - chemPhase P.N (X.φ t x) (X.σ t x) i)
  phase_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i,
    timeDeriv X.φ t x i + spatialDiv (fun y k => X.φ t y i * X.v t y k) x =
      spatialDiv (fun y k => tensorPhaseFlux R X t y i k) x +
        P.U (X.φ t x) (X.σ t x) i
  chemPot_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i,
    X.μ t x i = P.B * gradEnergyPhase P.a (X.φ t x) (spatialGrad (X.φ t) x) i -
      P.B * spatialDiv
        (fun y k => gradEnergyGrad P.a (X.φ t y) (spatialGrad (X.φ t) y) i k) x +
      P.A * partialDeriv P.Ψ i (X.φ t x) + chemPhase P.N (X.φ t x) (X.σ t x) i
  species_eq : ∀ t ∈ I, ∀ x ∈ Ω, ∀ m,
    timeDeriv X.σ t x m + spatialDiv (fun y k => X.σ t y m * X.v t y k) x =
      spatialDiv (fun y k => tensorSpeciesFlux P R X t y m k) x +
        P.S (X.φ t x) (X.σ t x) m

/-- Full contractions `C ∇(Pμ) : ∇(Pμ) + D ∇N_σ : ∇N_σ + |v|² / K`. -/
noncomputable def tensorDissipation {L M d : ℕ} (P : Model L M d)
    (R : TensorMobilities L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∑ i, ∑ k, tensorPhaseFlux R X t x i k * spatialGrad (projChemPot X t) x i k) +
    (∑ m, ∑ k, tensorSpeciesFlux P R X t x m k * spatialGrad (speciesPot P X t) x m k) +
    (∑ k, X.v t x k ^ 2) / P.K

/-- Energy flux with the fourth-order mobility fluxes and the projected gradient-energy term,
as in the boundary integrands of Theorem 2.1 and equations (2.36), (2.38)–(2.40). -/
noncomputable def tensorEnergyFlux {L M d : ℕ} (P : Model L M d)
    (R : TensorMobilities L M d) (X : State L M d) (t : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun k => (∑ i, tensorPhaseFlux R X t x i k * projChemPot X t x i) +
    P.B * (∑ i, tangentProj
      (fun j => gradEnergyGrad P.a (X.φ t x) (spatialGrad (X.φ t) x) j k) i *
        timeDeriv X.φ t x i) +
    (∑ m, tensorSpeciesFlux P R X t x m k * speciesPot P X t x m) -
    (P.N (X.φ t x) (X.σ t x) + X.p t x) * X.v t x k

/-- **Energy balance and its dissipative consequence.** On an open time set and a bounded
open spatial domain, smooth solutions with nonnegative phase fractions summing to one satisfy

`E' = ∫ x in Ω, -tensorDissipation + sourcePower - volumeChangePower
  + spatialDiv tensorEnergyFlux`.

Here `freeEnergy` is the Ginzburg–Landau energy `∫ Ω, A Ψ(φ) + B a(φ, ∇φ) + N(φ, σ)`.
`Model` supplies positive `K`, `A`, `B` and globally smooth potentials; its matrix mobilities
are unused. `TensorMobilities` supplies globally smooth fourth-order mobilities, and
`IsTensorSmoothSolution` supplies globally smooth fields, the simplex constraint and all five
equations, using these tensor fluxes. No symmetry or isotropy is imposed. Both source pairings
in `sourcePower`, `S · N_σ` and `U · Pμ`, have positive signs, as in the proof's equations
(2.36) and (2.39), correcting the printed sign in Theorem 2.1. The boundary contribution is
the integral of the divergence of `tensorEnergyFlux`.

If the time set is convex, the sources vanish along the solution and this boundary contribution
is zero at every time, the energy is antitone provided the full mobility quadratic contractions
are nonnegative. Phase positivity is required only on matrices whose every column is tangent
to the Gibbs simplex; species positivity is required on all species-gradient matrices.

The sharp-interface discussion is formal matched asymptotics for `A = β / ε` and `B = β * ε`,
with no triple junctions, rather than a convergence assertion. For the two-phase, one-nutrient
specialization, `twoPhaseState`, `productPotential`, `twoPhaseGradientEnergy`,
`twoPhaseChemicalEnergy` and `twoPhaseMobility` retain the normalization of (2.44)–(2.46):
`a = |∇φ₁|² + |∇φ₂|²`, `Ψ = 4φ₁²φ₂²`, `N = χσ * σ² / 2 + 2χφ * σ * φ₁`, and
`m = 4m₁m₂ / (m₁ + m₂)`. In this scalar-mobility specialization the seven interface conditions
(3.38) are represented by `IsTwoPhaseSharpInterface`, with jumps tumour minus host, normal
pointing into tumour, `TwoPhaseTrace.μ = (μ₂ - μ₁) / 2`, and
`surfaceTension = 2 * √2 / 3`. These include the Young–Laplace pressure jump and both
normal-velocity laws, complemented by the formal bulk equations (3.37). The existing
matrix-based multiphase jump API does not encode arbitrary fourth-order mobilities.

Source: H. Garcke, K. F. Lam, R. Nürnberg and E. Sitka, "A multiphase Cahn–Hilliard–Darcy
model for tumour growth with necrosis", arXiv:1701.06656v1 (2017), Theorem 2.1, its proof,
Remark 2.1 and Section 3.3, https://doi.org/10.48550/arXiv.1701.06656. -/
public theorem_wanted hasDerivAt_freeEnergy_and_antitoneOn
    {L M d : ℕ} (P : Model L M d) (R : TensorMobilities L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hX : IsTensorSmoothSolution P R X I Ω)
    (hφ : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i, 0 ≤ X.φ t x i) :
    (∀ t ∈ I, HasDerivAt (freeEnergy P X Ω)
      (∫ x in Ω, (-tensorDissipation P R X t x + sourcePower P X t x -
        volumeChangePower P X t x + spatialDiv (tensorEnergyFlux P R X t) x)) t) ∧
    (∀ (hIc : Convex ℝ I)
      (hC : ∀ u s (T : Fin L → Fin d → ℝ), (∀ k, ∑ i, T i k = 0) →
        0 ≤ ∑ i, ∑ k, ∑ j, ∑ n, R.C u s i k j n * T j n * T i k)
      (hD : ∀ u s (Q : Fin M → Fin d → ℝ),
        0 ≤ ∑ m, ∑ k, ∑ l, ∑ n, R.D u s m k l n * Q l n * Q m k)
      (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
      (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
      (hflux : ∀ t ∈ I, ∫ x in Ω, spatialDiv (tensorEnergyFlux P R X t) x = 0),
      AntitoneOn (freeEnergy P X Ω) I)

end WantedExt.Biology.MultiphaseTumourEnergyWanted
