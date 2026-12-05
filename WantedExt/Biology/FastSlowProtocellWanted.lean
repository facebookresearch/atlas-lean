/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Long-time behavior of the fast–slow protocell PDE

Weak measure-valued solutions converge either to the all-fast Dirac mass or to an
explicit Beta-type steady density, depending on the strength of between-protocell
selection relative to the Hölder exponent of the initial data near the all-slow state.
-/

@[expose] public section

namespace WantedExt.Biology.FastSlowProtocellWanted

open Filter MeasureTheory Set

/-- Protocell-level reproduction rate for the fast–slow model:
`G_FS(x) = x - η * x ^ 2`, where `x ∈ [0, 1]` is the slow-gene fraction of a protocell
and `η ∈ [0, 1]` tunes complementarity between the gene types. -/
def fastSlowFitness (η x : ℝ) : ℝ := x - η * x ^ 2

/-- Hölder exponent of the initial measure `μ₀` near the all-slow composition `x = 1`:
`θ = inf {Θ ≥ 0 : lim_{x → 0⁺} μ₀([1 - x, 1]) / x ^ Θ > 0}`.
It measures how much initial mass sits near `x = 1`.

This formalization requires the limit to be a finite positive constant `L`
(the Hölder constant `C_θ`), while the wiki page's bare `> 0` also allows an
infinite limit. The source's theorems assume the initial measure near `x = 1`
behaves "with associated finite, positive Hölder constant `C_θ`", which the
boundary case `λ = λ*` needs. -/
noncomputable def holderExponentNearOne (μ₀ : Measure ℝ) : ℝ :=
  sInf {Θ : ℝ | 0 ≤ Θ ∧ ∃ L : ℝ, 0 < L ∧
    Tendsto (fun x : ℝ => (μ₀ (Set.Icc (1 - x) 1)).toReal / Real.rpow x Θ)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds L)}

/-- Weak measure-valued solution of the fast–slow protocell PDE
`∂f/∂t = ∂/∂x[s x (1 - x) f] + λ f [G_FS - ⟨G_FS⟩]` with initial measure `μ₀`.
Each `μ t` for `t ≥ 0` is a probability measure supported on `[0, 1]`, `μ 0 = μ₀`,
and for every `C¹` test function `φ` the pairing `t ↦ ∫ φ dμ t` has, at each `t ≥ 0`,
the one-sided derivative within `Set.Ici 0` given by
`∫ (-s x (1 - x) φ'(x) + λ (G_FS(x) - ⟨G_FS⟩_{μ t}) φ(x)) dμ t`
(the flux coefficient `s x (1 - x)` vanishes at both endpoints, so no boundary terms
appear). The one-sided derivative keeps the condition at `t = 0` to forward times. -/
def IsProtocellSolution (s η lam : ℝ) (μ₀ : Measure ℝ) (μ : ℝ → Measure ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsProbabilityMeasure (μ t)) ∧
  (∀ t, 0 ≤ t → μ t (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
  μ 0 = μ₀ ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (fun u : ℝ => ∫ x, φ x ∂μ u)
      (∫ x, (-s * x * (1 - x) * deriv φ x +
        lam * (fastSlowFitness η x - ∫ y, fastSlowFitness η y ∂μ t) * φ x) ∂μ t)
      (Set.Ici 0) t

/-- Unnormalized steady-state density for the fast–slow protocell PDE:
`x ^ ((λ / s) * (1 - η) - θ - 1) * (1 - x) ^ (θ - 1) * exp(-λ * η * x / s)`.
In the coexistence regime `λ * (1 - η) > s * θ` with `θ > 0`, both power exponents
exceed `-1`, so this is integrable on `(0, 1)`. -/
noncomputable def protocellSteadyDensity (s η lam θ x : ℝ) : ℝ :=
  Real.rpow x ((lam / s) * (1 - η) - θ - 1) *
    Real.rpow (1 - x) (θ - 1) * Real.exp (-(lam * η * x / s))

/-- Normalizing constant `Z̃`: the integral of `protocellSteadyDensity` over `(0, 1)`. -/
noncomputable def protocellNormalizingConst (s η lam θ : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, protocellSteadyDensity s η lam θ x ∂volume

/-- The Beta-type steady-state law on `(0, 1)` with an exponential tilt:
the normalized `protocellSteadyDensity` against Lebesgue measure. Outside `(0, 1)` the
density is zero. In the coexistence regime this is the probability measure to which
solutions converge; no positivity hypothesis on `Z̃` is assumed globally since the
density is not integrable in the extinction regime. -/
noncomputable def protocellSteadyState (s η lam θ : ℝ) : Measure ℝ :=
  volume.withDensity fun x =>
    if x ∈ Set.Ioo (0 : ℝ) 1 then
      ENNReal.ofReal (protocellSteadyDensity s η lam θ x /
        protocellNormalizingConst s η lam θ)
    else 0

/-- Weak convergence `μ t ⇀ ν` as `t → ∞`: integrals against every bounded continuous
test function converge. -/
def TendstoWeakly (μ : ℝ → Measure ℝ) (ν : Measure ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    Tendsto (fun t : ℝ => ∫ x, g x ∂μ t) atTop (nhds (∫ x, g x ∂ν))

/-- **Long-time behavior of the fast–slow protocell PDE.** Let `s > 0` be the within-cell
advantage of fast genes, `η ∈ [0, 1]` the complementarity parameter, `λ > 0` the relative
strength of between-protocell competition, and `θ > 0` the Hölder exponent of the initial
measure `μ₀` near the all-slow composition `x = 1` (in the finite-positive-constant
formalization of `holderExponentNearOne`). For the weak measure-valued solution
`μ` of the protocell PDE starting from `μ₀`, as `t → ∞`:
- if `λ * (1 - η) ≤ s * θ`, then `μ t` converges weakly to the Dirac mass at `x = 0`
  (the all-fast composition): slow genes go extinct;
- if `s * θ < λ * (1 - η)`, then `μ t` converges weakly to the Beta-type steady density
  `Z̃⁻¹ x ^ ((λ / s) * (1 - η) - θ - 1) (1 - x) ^ (θ - 1) exp(-λ * η * x / s) dx`
  on `(0, 1)` (coexistence of both gene types within protocells).
Thus slow genes survive exactly when between-protocell selection exceeds the threshold
`λ* = s * θ / (1 - η)`; in particular for `η = 1` coexistence is impossible at every `λ`.
Positivity of `Z̃` is provable in the coexistence regime (both exponents exceed `-1`
and the density is positive on `(0, 1)`), so it is not assumed; the extinction
conclusions carry no `Z̃` hypothesis.

Source: Daniel B. Cooney, Fernando W. Rossine, Dylan H. Morris and Simon A. Levin,
"A PDE Model for Protocell Evolution and the Origin of Chromosomes via Multilevel
Selection", Bulletin of Mathematical Biology 84 (2022), 109,
https://doi.org/10.1007/s11538-022-01062-y. Preprint version: arXiv:2109.09357 (2021),
Section 2 (protocell PDE), Theorems on convergence to the steady density and to the delta
function, and the long-time behavior proposition for the fast–slow model,
https://doi.org/10.48550/arXiv.2109.09357. -/
theorem_wanted fastSlow_protocell_longTime {s η lam θ : ℝ}
    (μ₀ : Measure ℝ) (μ : ℝ → Measure ℝ)
    (hs : 0 < s) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hlam : 0 < lam) (hθ : 0 < θ)
    (hHolder : holderExponentNearOne μ₀ = θ)
    (hsol : IsProtocellSolution s η lam μ₀ μ) :
    (lam * (1 - η) ≤ s * θ → TendstoWeakly μ (Measure.dirac (0 : ℝ))) ∧
    (s * θ < lam * (1 - η) → TendstoWeakly μ (protocellSteadyState s η lam θ)) ∧
    (η = 1 → TendstoWeakly μ (Measure.dirac (0 : ℝ)))

end WantedExt.Biology.FastSlowProtocellWanted
