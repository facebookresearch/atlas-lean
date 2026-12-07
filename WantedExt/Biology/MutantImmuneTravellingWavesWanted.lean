/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three classes of travelling waves in the mutant–immune cell model

Slow invariant manifold reduction of a mutant epithelial / immune cell system
gives a two-component reaction–diffusion system. The bifurcation parameter
`σ` selects a bistable reaction with cut-off (`σ < 1`), a cubic Fisher
reaction (`σ = 1`) or a KPP reaction (`σ > 1`, no full-transition waves).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.MutantImmuneTravellingWavesWanted

open Filter Topology

/-- Immune coupling rate `b(σ) = β₂ / (β₂ σ + α₂)`. -/
noncomputable def bRate (β₂ α₂ σ : ℝ) : ℝ := β₂ / (β₂ * σ + α₂)

/-- Immune loss rate `β₁(σ) = α₂ / (σ β₂)` determined by the source relation
`σ = α₂ / (β₁ β₂)`. -/
noncomputable def beta1Of (β₂ α₂ σ : ℝ) : ℝ := α₂ / (σ * β₂)

/-- Immune growth factor `a(σ) = β₁ (β₂ σ + α₂)`. -/
def aRate (β₁ β₂ α₂ σ : ℝ) : ℝ := β₁ * (β₂ * σ + α₂)

/-- Fast immune source term of the reduced (LDS) system, equation (2.3) of the source:
`f(M, I) = a(σ) I (b(σ)(σ - 1) + b(σ) M - I) / (α₂ I + β₂ (1 - M))`, with `a = aRate` and
`b = bRate`. The source defines `f` by (2.3) for `(M, I) ∈ [0, 1]²`, with `β₁, β₂, α₂ > 0` and
`σ = α₂ / (β₁ β₂)`. Here `f` is defined for all real arguments, with `β₁` and `σ` independent, and
is `0` wherever `α₂ I + β₂ (1 - M) = 0`, which for `α₂, β₂ > 0` and `(M, I) ∈ [0, 1]²` happens
only at `(M, I) = (1, 0)`. -/
noncomputable def immuneSource (β₁ β₂ α₂ σ M I : ℝ) : ℝ :=
  aRate β₁ β₂ α₂ σ * I *
    (bRate β₂ α₂ σ * (σ - 1) + bRate β₂ α₂ σ * M - I) /
    (α₂ * I + β₂ * (1 - M))

/-- Slaved immune profile `H₀(X) = b(σ) (X - (1 - σ))₊`. -/
noncomputable def cutoffH (β₂ α₂ σ X : ℝ) : ℝ :=
  bRate β₂ α₂ σ * max (X - (1 - σ)) 0

/-- Reduced scalar reaction `F(X) = H₀(X) X (1 - X)`. -/
noncomputable def reducedReaction (β₂ α₂ σ X : ℝ) : ℝ :=
  cutoffH β₂ α₂ σ X * X * (1 - X)

/-- Full-transition wave (`EVP1`) with `β₁ = β₁(σ)`: a speed `v > 0` and profiles with
`(M z, I z) ∈ [0, 1]²` for every `z`, `(M, I) → (1, b(σ) σ)` as `z → -∞` and `(M, I) → (0, 0)` as
`z → +∞`, solving
`M″ + v M′ + I M (1 - M) = 0` and `D I″ + v I′ + δ⁻¹ f(M, I) = 0` at every `z`, the second
written as `I″ = -(v I′ + δ⁻¹ f(M, I)) / D`, where `f = immuneSource` with
`β₁ = β₁(σ) = beta1Of β₂ α₂ σ` and `M′`, `I′` are the given derivatives of `M`, `I`; the
source uses it with `D, δ > 0`. -/
def IsFPTW (D δ σ β₂ α₂ v : ℝ) (M I M' I' : ℝ → ℝ) : Prop :=
  0 < v ∧
  (∀ z, M z ∈ Set.Icc (0 : ℝ) 1 ∧ I z ∈ Set.Icc (0 : ℝ) 1) ∧
  Tendsto (fun z => (M z, I z)) atBot (nhds (1, bRate β₂ α₂ σ * σ)) ∧
  Tendsto (fun z => (M z, I z)) atTop (nhds ((0 : ℝ), (0 : ℝ))) ∧
  ∀ z, HasDerivAt M (M' z) z ∧ HasDerivAt I (I' z) z ∧
    HasDerivAt M' (-v * M' z - I z * M z * (1 - M z)) z ∧
    HasDerivAt I' ((-v * I' z -
      δ⁻¹ * immuneSource (beta1Of β₂ α₂ σ) β₂ α₂ σ (M z) (I z)) / D) z

/-- Upper-transition wave (`EVP3`) with `β₁ = β₁(σ)`: a speed `v > 0` and profiles with
`(M z, I z) ∈ [0, 1]²` for every `z`, `(M, I) → (1, b(σ) σ)` as `z → -∞` and
`(M, I) → (0, b(σ)(σ - 1))` as `z → +∞`, solving
`M″ + v M′ + I M (1 - M) = 0` and `D I″ + v I′ + δ⁻¹ f(M, I) = 0` at every `z`, the second
written as `I″ = -(v I′ + δ⁻¹ f(M, I)) / D`, where `f = immuneSource` with
`β₁ = β₁(σ) = beta1Of β₂ α₂ σ` and `M′`, `I′` are the given derivatives of `M`, `I`; the
source uses it with `D, δ > 0`. -/
def IsUPTW (D δ σ β₂ α₂ v : ℝ) (M I M' I' : ℝ → ℝ) : Prop :=
  0 < v ∧
  (∀ z, M z ∈ Set.Icc (0 : ℝ) 1 ∧ I z ∈ Set.Icc (0 : ℝ) 1) ∧
  Tendsto (fun z => (M z, I z)) atBot (nhds (1, bRate β₂ α₂ σ * σ)) ∧
  Tendsto (fun z => (M z, I z)) atTop (nhds ((0 : ℝ), bRate β₂ α₂ σ * (σ - 1))) ∧
  ∀ z, HasDerivAt M (M' z) z ∧ HasDerivAt I (I' z) z ∧
    HasDerivAt M' (-v * M' z - I z * M z * (1 - M z)) z ∧
    HasDerivAt I' ((-v * I' z -
      δ⁻¹ * immuneSource (beta1Of β₂ α₂ σ) β₂ α₂ σ (M z) (I z)) / D) z

/-- Lower-transition wave (`EVP2`) with `β₁ = β₁(σ)`: a speed `v > 0` and profiles with
`(M z, I z) ∈ [0, 1]²` for every `z`, `(M, I) → (0, b(σ)(σ - 1))` as `z → -∞` and
`(M, I) → (0, 0)` as `z → +∞`, solving
`M″ + v M′ + I M (1 - M) = 0` and `D I″ + v I′ + δ⁻¹ f(M, I) = 0` at every `z`, the second
written as `I″ = -(v I′ + δ⁻¹ f(M, I)) / D`, where `f = immuneSource` with
`β₁ = β₁(σ) = beta1Of β₂ α₂ σ` and `M′`, `I′` are the given derivatives of `M`, `I`; the
source uses it with `D, δ > 0`. -/
def IsLPTW (D δ σ β₂ α₂ v : ℝ) (M I M' I' : ℝ → ℝ) : Prop :=
  0 < v ∧
  (∀ z, M z ∈ Set.Icc (0 : ℝ) 1 ∧ I z ∈ Set.Icc (0 : ℝ) 1) ∧
  Tendsto (fun z => (M z, I z)) atBot (nhds ((0 : ℝ), bRate β₂ α₂ σ * (σ - 1))) ∧
  Tendsto (fun z => (M z, I z)) atTop (nhds ((0 : ℝ), (0 : ℝ))) ∧
  ∀ z, HasDerivAt M (M' z) z ∧ HasDerivAt I (I' z) z ∧
    HasDerivAt M' (-v * M' z - I z * M z * (1 - M z)) z ∧
    HasDerivAt I' ((-v * I' z -
      δ⁻¹ * immuneSource (beta1Of β₂ α₂ σ) β₂ α₂ σ (M z) (I z)) / D) z

/-- Reduced cut-off problem (`MVP1`): `M̃'' + v M̃' + F(M̃) = 0` with
`M̃ ∈ (0, 1)`, `1 → 0` limits, pinning `M̃(0) = 1 - σ`, monotone. -/
def IsCutoffProfile (β₂ α₂ σ v : ℝ) (M M' : ℝ → ℝ) : Prop :=
  (∀ z, M z ∈ Set.Ioo (0 : ℝ) 1) ∧
  Tendsto M atBot (nhds (1 : ℝ)) ∧ Tendsto M atTop (nhds (0 : ℝ)) ∧
  M 0 = 1 - σ ∧ Antitone M ∧
  ∀ z, HasDerivAt M (M' z) z ∧
    HasDerivAt M' (-v * M' z - reducedReaction β₂ α₂ σ (M z)) z

/-- Reduced cubic Fisher problem (`MVP2`): `M̃'' + v M̃' + b(1) M̃²(1-M̃) = 0`
with `M̃ ∈ (0, 1)`, `1 → 0` limits, pinning `M̃(0) = 1/2`, strictly decreasing. -/
def IsCubicFisherProfile (β₂ α₂ v : ℝ) (M M' : ℝ → ℝ) : Prop :=
  (∀ z, M z ∈ Set.Ioo (0 : ℝ) 1) ∧
  Tendsto M atBot (nhds (1 : ℝ)) ∧ Tendsto M atTop (nhds (0 : ℝ)) ∧
  M 0 = 1 / 2 ∧ StrictAnti M ∧
  ∀ z, HasDerivAt M (M' z) z ∧
    HasDerivAt M' (-v * M' z - bRate β₂ α₂ 1 * M z ^ 2 * (1 - M z)) z

/-- Minimal cubic Fisher speed `v*(1) = √(b(1)/2)`. -/
noncomputable def cubicMinSpeed (β₂ α₂ : ℝ) : ℝ :=
  Real.sqrt (bRate β₂ α₂ 1 / 2)

/-- Minimal-speed cubic Fisher profile `e^{-v*z}/(1+e^{-v*z})` with
`v* = √(b(1)/2)`. -/
noncomputable def cubicMinProfile (β₂ α₂ : ℝ) : ℝ → ℝ :=
  fun z => Real.exp (-(cubicMinSpeed β₂ α₂ * z)) /
    (1 + Real.exp (-(cubicMinSpeed β₂ α₂ * z)))

/-- KPP reaction `G(X) = X (1 - X) / (1 + γ X)` of the lower reduction. -/
noncomputable def kppReaction (γ X : ℝ) : ℝ := X * (1 - X) / (1 + γ * X)

/-- Saturation parameter `γ(σ) = α₂ b(σ) (σ - 1) / β₂`. -/
noncomputable def kppGamma (β₂ α₂ σ : ℝ) : ℝ :=
  α₂ * bRate β₂ α₂ σ * (σ - 1) / β₂

/-- Diffusive scale `C(σ,δ) = √(a(σ) b(σ) (σ-1) / (β₂ D δ))`, with
`y = C z`, `J = I/(b(σ)(σ-1))`, `v' = v/(D C)`. -/
noncomputable def kppScale (β₂ α₂ σ D δ : ℝ) : ℝ :=
  Real.sqrt (aRate (beta1Of β₂ α₂ σ) β₂ α₂ σ * bRate β₂ α₂ σ * (σ - 1) /
    (β₂ * (D * δ)))

/-- Exact minimal lower speed
`v_m^L(σ,δ) = 2 √(a(σ) b(σ) (σ-1) / β₂) √D / √δ`. -/
noncomputable def lowerMinSpeed (β₂ α₂ σ D δ : ℝ) : ℝ :=
  2 * Real.sqrt (aRate (beta1Of β₂ α₂ σ) β₂ α₂ σ * bRate β₂ α₂ σ *
    (σ - 1) / β₂) * Real.sqrt D / Real.sqrt δ

/-- Lower-transition scalar problem (`MVP3`): `J'' + v'J' + G(J) = 0` with
`J ∈ (0, 1]`, `1 → 0` limits, strictly decreasing. -/
def IsFKPPProfile (γ v' : ℝ) (J J' : ℝ → ℝ) : Prop :=
  (∀ y, J y ∈ Set.Ioc (0 : ℝ) 1) ∧
  Tendsto J atBot (nhds (1 : ℝ)) ∧ Tendsto J atTop (nhds (0 : ℝ)) ∧
  StrictAnti J ∧
  ∀ y, HasDerivAt J (J' y) y ∧
    HasDerivAt J' (-v' * J' y - kppReaction γ (J y)) y

/-- Upper-transition reaction `R(X) = X (1 + (σ-1)⁻¹ X) (1 - X)`: Fisher-type
without the KPP gradient constraint. -/
noncomputable def fisherReaction (σ X : ℝ) : ℝ :=
  X * (1 + (σ - 1)⁻¹ * X) * (1 - X)

/-- Upper scale `√(b(σ) (σ - 1))`, with `y = S z`, `V = v / S`. -/
noncomputable def upScale (β₂ α₂ σ : ℝ) : ℝ :=
  Real.sqrt (bRate β₂ α₂ σ * (σ - 1))

/-- Minimal rescaled upper speed `V_m(σ)`: the pushed-front value
`√2 √(σ-1) + (√2 √(σ-1))⁻¹` on `(1, 3/2)`, `2` on `[3/2, ∞)`. -/
noncomputable def upperMinSpeed (σ : ℝ) : ℝ :=
  if σ < 3 / 2 then
    Real.sqrt 2 * Real.sqrt (σ - 1) + (Real.sqrt 2 * Real.sqrt (σ - 1))⁻¹
  else 2

/-- Minimal physical upper speed `V_m^u(σ) = V_m(σ) √(b(σ) (σ-1))`. -/
noncomputable def upperMinSpeedPhys (β₂ α₂ σ : ℝ) : ℝ :=
  upperMinSpeed σ * Real.sqrt (bRate β₂ α₂ σ * (σ - 1))

/-- Upper-transition scalar problem (`MVP4`): `M'' + VM' + R(M) = 0` with
`M ∈ (0, 1)`, `1 → 0` limits, strictly decreasing. -/
def IsFisherProfile (σ V : ℝ) (M M' : ℝ → ℝ) : Prop :=
  (∀ y, M y ∈ Set.Ioo (0 : ℝ) 1) ∧
  Tendsto M atBot (nhds (1 : ℝ)) ∧ Tendsto M atTop (nhds (0 : ℝ)) ∧
  StrictAnti M ∧
  ∀ y, HasDerivAt M (M' y) y ∧
    HasDerivAt M' (-V * M' y - fisherReaction σ (M y)) y

/-- **Three classes of travelling waves in the mutant–immune cell model.**
For `δ` sufficiently small, with `D, β₂, α₂ > 0` and `β₁(σ) = α₂/(σβ₂)`
(so `σ = α₂/(β₁β₂)` as in the source): (1) if `δ ≤ σ < 1` there is a unique
pinned full-transition wave with speed `v → v*(σ)` as `δ → 0`, where `v*` is
the unique speed with a monotone pinned reduced cut-off profile, continuous
and increasing on `(0, 1)`, `O(σ^{3/2})` at `0⁺`, tending to `√(b(1)/2)` at
`1⁻`, with exponential tail `(1-σ)e^{-v*z}` on `z ≥ 0`; the full mutant
profile converges uniformly to the reduced profile and the immune profile to
the slaved profile `H₀`; (2) if `σ = 1` there is a unique (up to translation)
full-transition wave for each `v ≥ v_m(δ)` with `v_m → √(b(1)/2)` and none
below; the reduced cubic Fisher problem has a unique pinned profile for each
`v ≥ √(b(1)/2)` and none below, logistic at the minimum and with algebraic
`v/(b(1)z)` decay above, and the full waves converge uniformly to them;
(3) if `σ > 1` there are no full-transition waves; lower-transition waves
have `M ≡ 0` and reduce exactly to the KPP problem `J'' + v'J' + G(J) = 0`
with `G(X) = X(1-X)/(1+γX) ≤ X`, while upper-transition waves reduce at
leading order to the Fisher problem with reaction `X(1+(σ-1)⁻¹X)(1-X)`,
which is Fisher-type without the KPP gradient constraint. Pinning
`M(0) = 1 - σ` (resp. `1/2`) fixes translation; endstates `(1, bσ)`,
`(0, b(σ-1))`, `(0, 0)` and positivity are the source's conditions.

Sources: B. van Rensburg, D. J. Needham, F. Spill and A. Tzella, "The role of
mutants in the spatio-temporal progression of inflammatory bowel disease:
three classes of permanent form travelling waves", arXiv:2501.07205, Section 2
and Section 4 (Definitions 4.1–4.3, Theorems 4.1–4.9),
https://doi.org/10.48550/arXiv.2501.07205. Published version: SIAM Journal on
Applied Dynamical Systems 25(2) (2026), 902–939,
https://doi.org/10.1137/25m1781760. -/
public theorem_wanted travellingWaveClassification
    {D β₂ α₂ : ℝ} (hD : 0 < D) (hβ₂ : 0 < β₂) (hα₂ : 0 < α₂) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∃ vStar : ℝ → ℝ, ∃ vFull vMinU : ℝ → ℝ → ℝ, ∃ vMin : ℝ → ℝ,
      (∀ σ : ℝ, 0 < σ → σ * beta1Of β₂ α₂ σ * β₂ = α₂) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, 0 < vStar σ) ∧
      ContinuousOn vStar (Set.Ioo (0 : ℝ) 1) ∧
      StrictMonoOn vStar (Set.Ioo (0 : ℝ) 1) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) vStar
        (fun σ => Real.rpow σ (3 / 2 : ℝ)) ∧
      Tendsto vStar (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)))
        (nhds (cubicMinSpeed β₂ α₂)) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∀ v : ℝ,
        (∃ M M' : ℝ → ℝ, IsCutoffProfile β₂ α₂ σ v M M') ↔ v = vStar σ) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∃ M M' : ℝ → ℝ,
        IsCutoffProfile β₂ α₂ σ (vStar σ) M M' ∧
        (∀ M₂ M₂' : ℝ → ℝ, IsCutoffProfile β₂ α₂ σ (vStar σ) M₂ M₂' → M₂ = M) ∧
        ∀ z : ℝ, 0 ≤ z → M z = (1 - σ) * Real.exp (-(vStar σ * z))) ∧
      (∀ v : ℝ, cubicMinSpeed β₂ α₂ ≤ v → ∃ M M' : ℝ → ℝ,
        IsCubicFisherProfile β₂ α₂ v M M' ∧
        (∀ M₂ M₂' : ℝ → ℝ, IsCubicFisherProfile β₂ α₂ v M₂ M₂' → M₂ = M) ∧
        (v = cubicMinSpeed β₂ α₂ → M = cubicMinProfile β₂ α₂) ∧
        (cubicMinSpeed β₂ α₂ < v →
          Asymptotics.IsEquivalent atTop M
            (fun z => v / (bRate β₂ α₂ 1 * z)))) ∧
      (∀ v : ℝ, 0 ≤ v → v < cubicMinSpeed β₂ α₂ →
        ¬ ∃ M M' : ℝ → ℝ, IsCubicFisherProfile β₂ α₂ v M M') ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun d => vFull d σ) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (vStar σ))) ∧
      Tendsto vMin (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
        (nhds (cubicMinSpeed β₂ α₂)) ∧
      (∀ σ : ℝ, 1 < σ →
        Tendsto (fun d => vMinU d σ) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (upperMinSpeedPhys β₂ α₂ σ))) ∧
      (∀ σ : ℝ, 1 < σ → ∀ v' : ℝ,
        (∃ J J' : ℝ → ℝ, IsFKPPProfile (kppGamma β₂ α₂ σ) v' J J') ↔
          2 ≤ v') ∧
      (∀ σ : ℝ, 1 < σ → ∀ X ∈ Set.Icc (0 : ℝ) 1,
        kppReaction (kppGamma β₂ α₂ σ) X ≤ X) ∧
      (∀ σ : ℝ, 1 < σ → ∀ V : ℝ,
        (∃ M M' : ℝ → ℝ, IsFisherProfile σ V M M') ↔ upperMinSpeed σ ≤ V) ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ σ : ℝ, δ ≤ σ → σ < 1 →
        ∃ M I M' I' : ℝ → ℝ, IsFPTW D δ σ β₂ α₂ (vFull δ σ) M I M' I' ∧
          M 0 = 1 - σ ∧
          ∀ (v' : ℝ) (M₂ I₂ M₂' I₂' : ℝ → ℝ),
            IsFPTW D δ σ β₂ α₂ v' M₂ I₂ M₂' I₂' → M₂ 0 = 1 - σ →
              (v' = vFull δ σ ∧ M₂ = M ∧ I₂ = I)) ∧
      (∀ σ ∈ Set.Ioo (0 : ℝ) 1, ∃ MFull IFull : ℝ → ℝ → ℝ,
        ∃ Mred Mred' : ℝ → ℝ,
        IsCutoffProfile β₂ α₂ σ (vStar σ) Mred Mred' ∧
        (∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ∃ M' I' : ℝ → ℝ,
          IsFPTW D d σ β₂ α₂ (vFull d σ) (MFull d) (IFull d) M' I' ∧
          MFull d 0 = 1 - σ) ∧
        TendstoUniformly (fun d z => MFull d z) Mred
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) ∧
        ∀ z : ℝ, Tendsto (fun d => IFull d z)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (nhds (cutoffH β₂ α₂ σ (Mred z)))) ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ →
        0 < vMin δ ∧
        (∀ v : ℝ, vMin δ ≤ v →
          ∃ M I M' I' : ℝ → ℝ, IsFPTW D δ 1 β₂ α₂ v M I M' I' ∧
            ∀ M₂ I₂ M₂' I₂' : ℝ → ℝ, IsFPTW D δ 1 β₂ α₂ v M₂ I₂ M₂' I₂' →
              ∃ ξ : ℝ, ∀ z, M₂ z = M (z + ξ) ∧ I₂ z = I (z + ξ)) ∧
        ∀ v : ℝ, 0 ≤ v → v < vMin δ →
          ¬ ∃ M I M' I' : ℝ → ℝ, IsFPTW D δ 1 β₂ α₂ v M I M' I') ∧
      (∃ MFull IFull : ℝ → ℝ → ℝ, ∃ Mred Mred' : ℝ → ℝ,
        IsCubicFisherProfile β₂ α₂ (cubicMinSpeed β₂ α₂) Mred Mred' ∧
        Mred = cubicMinProfile β₂ α₂ ∧
        (∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ∃ M' I' : ℝ → ℝ,
          IsFPTW D d 1 β₂ α₂ (vMin d) (MFull d) (IFull d) M' I' ∧
          MFull d 0 = 1 / 2) ∧
        TendstoUniformly (fun d z => MFull d z) Mred
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) ∧
        TendstoUniformly (fun d z => IFull d z)
          (fun z => bRate β₂ α₂ 1 * Mred z)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))) ∧
      (∀ v : ℝ, cubicMinSpeed β₂ α₂ < v → ∃ MFull IFull : ℝ → ℝ → ℝ,
        ∃ Mred Mred' : ℝ → ℝ,
        IsCubicFisherProfile β₂ α₂ v Mred Mred' ∧
        (∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ∃ M' I' : ℝ → ℝ,
          IsFPTW D d 1 β₂ α₂ v (MFull d) (IFull d) M' I' ∧
          MFull d 0 = 1 / 2) ∧
        TendstoUniformly (fun d z => MFull d z) Mred
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) ∧
        TendstoUniformly (fun d z => IFull d z)
          (fun z => bRate β₂ α₂ 1 * Mred z)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))) ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ σ : ℝ, 1 < σ →
        (¬ ∃ (v : ℝ) (M I M' I' : ℝ → ℝ),
          IsFPTW D δ σ β₂ α₂ v M I M' I') ∧
        (∀ (v : ℝ) (M I M' I' : ℝ → ℝ), IsLPTW D δ σ β₂ α₂ v M I M' I' →
          (∀ z, M z = 0) ∧ (∀ z, 0 < I z) ∧
          ∃ J' : ℝ → ℝ, IsFKPPProfile (kppGamma β₂ α₂ σ)
            (v / (D * kppScale β₂ α₂ σ D δ))
            (fun y => I (y / kppScale β₂ α₂ σ D δ) /
              (bRate β₂ α₂ σ * (σ - 1))) J') ∧
        (∀ v : ℝ, lowerMinSpeed β₂ α₂ σ D δ ≤ v →
          ∃ M I M' I' : ℝ → ℝ, IsLPTW D δ σ β₂ α₂ v M I M' I' ∧
            ∀ M₂ I₂ M₂' I₂' : ℝ → ℝ, IsLPTW D δ σ β₂ α₂ v M₂ I₂ M₂' I₂' →
              ∃ ξ : ℝ, ∀ z, M₂ z = M (z + ξ) ∧ I₂ z = I (z + ξ)) ∧
        ∀ v : ℝ, 0 ≤ v → v < lowerMinSpeed β₂ α₂ σ D δ →
          ¬ ∃ M I M' I' : ℝ → ℝ, IsLPTW D δ σ β₂ α₂ v M I M' I') ∧
      (∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ σ : ℝ, 1 < σ →
        (∀ v : ℝ, vMinU δ σ ≤ v →
          ∃ M I M' I' : ℝ → ℝ, IsUPTW D δ σ β₂ α₂ v M I M' I' ∧
            ∀ M₂ I₂ M₂' I₂' : ℝ → ℝ, IsUPTW D δ σ β₂ α₂ v M₂ I₂ M₂' I₂' →
              ∃ ξ : ℝ, ∀ z, M₂ z = M (z + ξ) ∧ I₂ z = I (z + ξ)) ∧
        ∀ v : ℝ, 0 ≤ v → v < vMinU δ σ →
          ¬ ∃ M I M' I' : ℝ → ℝ, IsUPTW D δ σ β₂ α₂ v M I M' I') ∧
      ∀ σ : ℝ, 1 < σ → ∀ V : ℝ, upperMinSpeed σ < V →
        ∃ MFull IFull : ℝ → ℝ → ℝ, ∃ ξ : ℝ → ℝ, ∃ Mstar Mstar' : ℝ → ℝ,
        IsFisherProfile σ V Mstar Mstar' ∧
        (∀ᶠ d in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), ∃ M' I' : ℝ → ℝ,
          IsUPTW D d σ β₂ α₂ (V * upScale β₂ α₂ σ) (MFull d) (IFull d)
            M' I') ∧
        TendstoUniformly (fun d y => MFull d (y / upScale β₂ α₂ σ + ξ d))
          Mstar (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) ∧
        TendstoUniformly (fun d z => IFull d (z + ξ d))
          (fun z => bRate β₂ α₂ σ * ((σ - 1) + Mstar (upScale β₂ α₂ σ * z)))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))

end WantedExt.Biology.MutantImmuneTravellingWavesWanted
