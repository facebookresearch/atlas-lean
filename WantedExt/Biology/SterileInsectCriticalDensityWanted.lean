/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Critical sterile-male density and bistability in the SIT/IIT mosquito model

Let `E`, `M`, `F` be the densities of eggs, fertile wild males and fertile (mated) females, and let
`Mᵢ ≥ 0` be a constant density of released sterilizing males of mating competitiveness `γ > 0`:

`E' = b F (1 - E / K) - (ν_E + μ_E) E`, `M' = (1 - r) ν_E E - μ_M M`,
`F' = r ν_E E (1 - exp (-β (M + γ Mᵢ))) M / (M + γ Mᵢ) - μ_F F`

(`field`, on the state `(E, M, F)`; the quotient is `0` when `M + γ Mᵢ = 0`). With the basic
offspring number `𝒩 = b r ν_E / (μ_F (ν_E + μ_E))`, `λ = μ_M / ((1 - r) ν_E K)` and `ψ = λ / β`,
the page describes the global dynamics through the critical density `Mᵢ^crit` (`critical`).
Stability notions are relative to the nonnegative orthant and conditional on forward integral
curves; basins are the sets of orthant points all of whose forward integral curves converge.

Source: M. Strugarek, H. Bossin and Y. Dumont, "On the use of the sterile insect technique or the
incompatible insect technique to reduce or eliminate mosquito populations", arXiv:1805.10150 (2018),
<https://doi.org/10.48550/arXiv.1805.10150> — Lemmas 2–3 (monotonicity, steady-state count),
Propositions 2.3 and 2.4 (global behaviour and separatrix), Remarks 2.1–2.2 and Appendix A (study
of `f`); published version Applied Mathematical Modelling 68 (2019), 443–470,
<https://doi.org/10.1016/j.apm.2018.11.026>; locators refer to the arXiv version.
-/

@[expose] public section

namespace WantedExt.Biology.SterileInsectCriticalDensityWanted

open Filter Set Topology

/-- The parameters of the model: egg-laying rate `b`, egg hatching rate `ν_E`, egg mortality
`μ_E`, female sex ratio `r`, male and female mortality `μ_M`, `μ_F`, egg carrying capacity `K`,
mating parameter `β`, sterile competitiveness `γ` and the constant sterile-male density `Mᵢ`.

Source: Strugarek, Bossin and Dumont (2018), System (2), Section 1.2 (p. 4) and the constant
`Mᵢ` in Section 2.1 (p. 6), <https://doi.org/10.48550/arXiv.1805.10150>. -/
structure Params where
  /-- The egg-laying rate `b`. -/
  b : ℝ
  /-- The egg hatching rate `ν_E`. -/
  νE : ℝ
  /-- The egg mortality `μ_E`. -/
  μE : ℝ
  /-- The female sex ratio `r`. -/
  r : ℝ
  /-- The male mortality `μ_M`. -/
  μM : ℝ
  /-- The female mortality `μ_F`. -/
  μF : ℝ
  /-- The egg carrying capacity `K`. -/
  K : ℝ
  /-- The mating parameter `β`. -/
  β : ℝ
  /-- The mating competitiveness `γ` of the released males. -/
  γ : ℝ
  /-- The constant density `Mᵢ` of released sterilizing males. -/
  Mi : ℝ

namespace Params

/-- All rates, `K`, `β` and `γ` are positive, `0 < r < 1` and `Mᵢ ≥ 0`.

Source: Strugarek, Bossin and Dumont (2018), System (2), Section 1.2 (p. 4),
<https://doi.org/10.48550/arXiv.1805.10150>. -/
structure Admissible (P : Params) : Prop where
  b_pos : 0 < P.b
  νE_pos : 0 < P.νE
  μE_pos : 0 < P.μE
  r_pos : 0 < P.r
  r_lt_one : P.r < 1
  μM_pos : 0 < P.μM
  μF_pos : 0 < P.μF
  K_pos : 0 < P.K
  β_pos : 0 < P.β
  γ_pos : 0 < P.γ
  Mi_nonneg : 0 ≤ P.Mi

/-- The vector field on the state `(E, M, F)` (`x 0 = E`, `x 1 = M`, `x 2 = F`):
`E' = b F (1 - E / K) - (ν_E + μ_E) E`, `M' = (1 - r) ν_E E - μ_M M`,
`F' = r ν_E E (1 - exp (-β (M + γ Mᵢ))) M / (M + γ Mᵢ) - μ_F F`.

Source: Strugarek, Bossin and Dumont (2018), System (2), Section 1.2 (p. 4),
<https://doi.org/10.48550/arXiv.1805.10150>. -/
noncomputable def field (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.b * x 2 * (1 - x 0 / P.K) - (P.νE + P.μE) * x 0,
    (1 - P.r) * P.νE * x 0 - P.μM * x 1,
    P.r * P.νE * x 0 * (1 - Real.exp (-P.β * (x 1 + P.γ * P.Mi))) *
        (x 1 / (x 1 + P.γ * P.Mi)) - P.μF * x 2]

/-- The basic offspring number `𝒩 = b r ν_E / (μ_F (ν_E + μ_E))`.

Source: Strugarek, Bossin and Dumont (2018), Section 2, <https://doi.org/10.48550/arXiv.1805.10150>.
-/
noncomputable def N (P : Params) : ℝ := P.b * P.r * P.νE / (P.μF * (P.νE + P.μE))

/-- The ratio `λ = μ_M / ((1 - r) ν_E K)`.

Source: Strugarek, Bossin and Dumont (2018), Section 2, <https://doi.org/10.48550/arXiv.1805.10150>.
-/
noncomputable def lam (P : Params) : ℝ := P.μM / ((1 - P.r) * P.νE * P.K)

/-- The Allee ratio `ψ = λ / β`.

Source: Strugarek, Bossin and Dumont (2018), Section 2, <https://doi.org/10.48550/arXiv.1805.10150>.
-/
noncomputable def psi (P : Params) : ℝ := P.lam / P.β

/-- The scalar function `f(x, y) = x (1 - ψ x) (1 - exp (-(x + y))) - (x + y) / 𝒩` of the source
(the theorem relates its roots in `x = β M*`, with `y = β γ Mᵢ`, to the positive steady states).

Source: Strugarek, Bossin and Dumont (2018), Equation (4), Section 2.1 (p. 6) (the function `f`,
studied in Appendix A.1),
<https://doi.org/10.48550/arXiv.1805.10150>. -/
noncomputable def f (P : Params) (x y : ℝ) : ℝ :=
  x * (1 - P.psi * x) * (1 - Real.exp (-(x + y))) - (x + y) / P.N

/-- The expression maximized in the critical density,
`-log θ - (1 / (2 ψ)) (1 - √(1 + (4 ψ / 𝒩) log θ / (1 - θ)))`.

Source: Strugarek, Bossin and Dumont (2018), Lemma 3 (p. 7) (the definition of `Mᵢ^crit`),
<https://doi.org/10.48550/arXiv.1805.10150>. -/
noncomputable def criticalIntegrand (P : Params) (θ : ℝ) : ℝ :=
  -Real.log θ - 1 / (2 * P.psi) *
    (1 - Real.sqrt (1 + 4 * P.psi / P.N * Real.log θ / (1 - θ)))

/-- The critical sterile-male density `Mᵢ^crit = (1 / (γ β)) max_{θ ∈ [θ₀, 1]} g(θ)`, with `g` the
function `criticalIntegrand`. It is meant for the solution `θ₀ ∈ (0, 1)` of
`1 - θ₀ = -(4 ψ / 𝒩) log θ₀` (the theorem uses it only there). The maximum is taken as the
supremum over `[θ₀, 1)`, which equals the maximum of the continuous extension to `θ = 1`.

Source: Strugarek, Bossin and Dumont (2018), Lemma 3 (p. 7),
<https://doi.org/10.48550/arXiv.1805.10150>.
-/
noncomputable def critical (P : Params) (θ₀ : ℝ) : ℝ :=
  1 / (P.γ * P.β) * sSup (P.criticalIntegrand '' Ico θ₀ 1)

/-- A positive steady state: all coordinates positive and the field vanishes.

Source: Strugarek, Bossin and Dumont (2018), Lemma 3, <https://doi.org/10.48550/arXiv.1805.10150>.
-/
def IsPositiveSteadyState (P : Params) (x : Fin 3 → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ P.field x = 0

/-- The nonnegative orthant `ℝ³₊`.

Source: Strugarek, Bossin and Dumont (2018), Section 2, <https://doi.org/10.48550/arXiv.1805.10150>.
-/
def Orthant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- An equilibrium `x` is **locally asymptotically stable** relative to the orthant: forward
integral curves starting in the orthant close enough to `x` stay arbitrarily close to it and
converge to it.

Source: derived here from the model of Strugarek, Bossin and Dumont (2018),
<https://doi.org/10.48550/arXiv.1805.10150>; not a statement of the source. -/
def IsLocallyAsymptoticallyStable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  (∀ ρ > 0, ∃ s > 0, ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant → dist (y 0) x < s →
      ∀ t, 0 ≤ t → dist (y t) x < ρ) ∧
  ∃ s > 0, ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant → dist (y 0) x < s →
      Tendsto y atTop (𝓝 x)

/-- An equilibrium `x` is **unstable** relative to the orthant: there is `ρ > 0` such that
arbitrarily close points of the orthant start a solution segment, inside the orthant, that
reaches distance at least `ρ` from `x`.

Source: derived here from the model of Strugarek, Bossin and Dumont (2018),
<https://doi.org/10.48550/arXiv.1805.10150>; not a statement of the source. -/
def IsUnstable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ ρ > 0, ∀ s > 0, ∃ x₀ ∈ Orthant, dist x₀ x < s ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → Fin 3 → ℝ, y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧ (∀ t ∈ Icc 0 T, y t ∈ Orthant) ∧
      ρ ≤ dist (y T) x

/-- The **basin** of an equilibrium `a`: the points of the orthant from which every forward
integral curve converges to `a`.

Source: derived here from the model of Strugarek, Bossin and Dumont (2018),
<https://doi.org/10.48550/arXiv.1805.10150>; not a statement of the source. -/
def basin (P : Params) (a : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ Orthant ∧ ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 = x → Tendsto y atTop (𝓝 a)}

/-- The origin is **globally asymptotically stable** relative to the orthant: it is locally
asymptotically stable and every forward integral curve from the orthant converges to it.

Source: derived here from the model of Strugarek, Bossin and Dumont (2018),
<https://doi.org/10.48550/arXiv.1805.10150>; not a statement of the source. -/
def IsGloballyAsymptoticallyStableOrigin (P : Params) : Prop :=
  P.IsLocallyAsymptoticallyStable 0 ∧ ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant → Tendsto y atTop (𝓝 0)

end Params

open Params

/-- **Critical sterile-male density and bistability in the SIT/IIT mosquito model** (Strugarek,
Bossin and Dumont). For admissible parameters with `Mᵢ ≥ 0`:

0. The system is cooperative at the points of `{0 ≤ E ≤ K, M, F ≥ 0}` where `M + γ Mᵢ > 0`, this
   set is forward invariant, and every forward integral curve from the orthant enters it in finite
   time.
1. If `𝒩 ≤ 4 ψ` there is no positive steady state and the origin is globally asymptotically
   stable.
2. If `𝒩 > 4 ψ`, there is a unique `θ₀ ∈ (0, 1)` with `1 - θ₀ = -(4 ψ / 𝒩) log θ₀`, and, with
   `Mᵢ^crit` built from it: if `𝒩 ≤ 1` then `Mᵢ^crit < 0`; if `Mᵢ^crit > 0` then for
   `Mᵢ > Mᵢ^crit` there is no positive steady state and the origin is globally asymptotically
   stable, for `Mᵢ = Mᵢ^crit` there is exactly one, and for `0 ≤ Mᵢ < Mᵢ^crit` there are exactly
   two, `E₋ ≪ E₊` (coordinatewise), with `E₋` unstable and `E₊` locally asymptotically stable.
3. (Bistability) For `0 ≤ Mᵢ < Mᵢ^crit` there is a set `Σ ∋ E₋` of pairwise order-unrelated
   points such that the orthant is the union of `Σ`, the points below `Σ` (the basin of the
   origin) and the points above `Σ` (the basin of `E₊`); in particular the basin of the origin
   contains `{x ∈ ℝ³₊ | x ≤ E₋, x ≠ E₋}`. The separatrix `Σ` is a two-dimensional topological
   manifold away from the boundary of the orthant: `Σ ∩ (0, ∞)³` has a (boundaryless) atlas
   modelled on `ℝ²` (the source proves that it is the radial graph of a function over the open
   simplex; the behaviour of `Σ` on the boundary faces is not stated, and `Σ` is not claimed to be
   smooth or a stable manifold).
4. The positive steady states are the points `(K λ M*, M*, K (ν_E + μ_E) λ M* / (b (1 - λ M*)))`
   with `M* > 0`, `λ M* < 1` and `f(β M*, β γ Mᵢ) = 0`.

Source: Strugarek, Bossin and Dumont (2018), Lemmas 2–3, Propositions 2.3 and 2.4 and
Appendix A.1, <https://doi.org/10.48550/arXiv.1805.10150>. -/
theorem_wanted sit_iit_critical_density_and_bistability (P : Params) (hP : P.Admissible) :
    (∀ x ∈ {x : Fin 3 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ P.K ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}, 0 < x 1 + P.γ * P.Mi →
      ∀ i j, i ≠ j → 0 ≤ fderiv ℝ P.field x (Pi.single j 1) i) ∧
    (∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
      0 ≤ y 0 0 → y 0 0 ≤ P.K → 0 ≤ y 0 1 → 0 ≤ y 0 2 →
      ∀ t, 0 ≤ t → 0 ≤ y t 0 ∧ y t 0 ≤ P.K ∧ 0 ≤ y t 1 ∧ 0 ≤ y t 2) ∧
    (∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant →
      ∃ T, 0 ≤ T ∧ 0 ≤ y T 0 ∧ y T 0 ≤ P.K ∧ 0 ≤ y T 1 ∧ 0 ≤ y T 2) ∧
    (P.N ≤ 4 * P.psi →
      (∀ x, ¬ P.IsPositiveSteadyState x) ∧ P.IsGloballyAsymptoticallyStableOrigin) ∧
    (4 * P.psi < P.N →
      (∃! θ₀ : ℝ, θ₀ ∈ Ioo (0 : ℝ) 1 ∧ 1 - θ₀ = -(4 * P.psi / P.N) * Real.log θ₀) ∧
      ∀ θ₀ ∈ Ioo (0 : ℝ) 1, 1 - θ₀ = -(4 * P.psi / P.N) * Real.log θ₀ →
        (P.N ≤ 1 → P.critical θ₀ < 0) ∧
        (0 < P.critical θ₀ →
          (P.critical θ₀ < P.Mi →
            (∀ x, ¬ P.IsPositiveSteadyState x) ∧ P.IsGloballyAsymptoticallyStableOrigin) ∧
          (P.Mi = P.critical θ₀ → ∃! x, P.IsPositiveSteadyState x) ∧
          (P.Mi < P.critical θ₀ →
            ∃ xm xp : Fin 3 → ℝ, (∀ i, xm i < xp i) ∧
              (∀ x, P.IsPositiveSteadyState x ↔ x = xm ∨ x = xp) ∧
              P.IsUnstable xm ∧ P.IsLocallyAsymptoticallyStable xp ∧
              ∃ Sep : Set (Fin 3 → ℝ), xm ∈ Sep ∧ Sep ⊆ Orthant ∧
                (∀ x ∈ Sep, ∀ y ∈ Sep, x ≠ y → ¬ x ≤ y) ∧
                Orthant = {x | x ∈ Orthant ∧ ∃ σ ∈ Sep, x ≤ σ ∧ x ∉ Sep} ∪ Sep ∪
                  {x | x ∈ Orthant ∧ ∃ σ ∈ Sep, σ ≤ x ∧ x ∉ Sep} ∧
                {x | x ∈ Orthant ∧ ∃ σ ∈ Sep, x ≤ σ ∧ x ∉ Sep} = P.basin 0 ∧
                {x | x ∈ Orthant ∧ ∃ σ ∈ Sep, σ ≤ x ∧ x ∉ Sep} = P.basin xp ∧
                {x | x ∈ Orthant ∧ x ≤ xm ∧ x ≠ xm} ⊆ P.basin 0 ∧
                Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 2))
                  ↥(Sep ∩ {x : Fin 3 → ℝ | ∀ i, 0 < x i}))))) ∧
    (∀ x : Fin 3 → ℝ, P.IsPositiveSteadyState x ↔
      0 < x 1 ∧ P.lam * x 1 < 1 ∧ P.f (P.β * x 1) (P.β * P.γ * P.Mi) = 0 ∧
        x 0 = P.K * P.lam * x 1 ∧
        x 2 = P.K * (P.νE + P.μE) / P.b * (P.lam * x 1 / (1 - P.lam * x 1)))

end WantedExt.Biology.SterileInsectCriticalDensityWanted
