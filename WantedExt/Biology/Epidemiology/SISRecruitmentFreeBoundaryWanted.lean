/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Free-boundary limit of the diffusive SIS model with recruitment and disease death

As the infected diffusion rate tends to zero, the endemic equilibria of the
diffusive SIS system with recruitment and disease-induced death converge, along
a subsequence, to a susceptible limit in `W^{1,2}` solving a free-boundary
problem and an infected limit that is a Radon measure supported on the contact
set where the susceptible limit touches the risk function.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- The risk function `h = (γ + η) / β` of the SIS model with recruitment and
disease-induced death (Peng, Wang, Zhang and Zhou 2023, Section 2). -/
noncomputable def riskFunction (β γ η : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (γ x + η x) / β x

/-- The highest-risk set `Θ_h = {x ∈ [0, L] : h x = hmin}`, where the risk
function attains its minimum. -/
def highRiskSet (β γ η : ℝ → ℝ) (L hmin : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (0 : ℝ) L | riskFunction β γ η x = hmin}

/-- An endemic equilibrium `(S, I)` of the SIS system with recruitment `Λ` and
disease-induced death on `(0, L)` with homogeneous Neumann boundary conditions:
a `C²` positive steady state of `S_t - dS S_xx = Λ - S - β S I + γ I` and
`I_t - dI I_xx = β S I - (γ + η) I` with vanishing one-sided normal derivatives
within `[0, L]` at the endpoints (Peng, Wang, Zhang and Zhou 2023, system
(1.4)-(1.6) of the arXiv preprint). -/
def IsEndemicEquilibrium (L dS dI Λ : ℝ) (β γ η S I : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 S (Set.Icc (0 : ℝ) L) ∧
    ContDiffOn ℝ 2 I (Set.Icc (0 : ℝ) L) ∧
    derivWithin S (Set.Icc (0 : ℝ) L) 0 = 0 ∧
    derivWithin S (Set.Icc (0 : ℝ) L) L = 0 ∧
    derivWithin I (Set.Icc (0 : ℝ) L) 0 = 0 ∧
    derivWithin I (Set.Icc (0 : ℝ) L) L = 0 ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) L,
      -dS * deriv (deriv S) x = Λ - S x - β x * S x * I x + γ x * I x) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) L,
      -dI * deriv (deriv I) x = β x * S x * I x - (γ x + η x) * I x) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < S x ∧ 0 < I x

/-- Weak derivative on `(0, L)`: `g` is the weak derivative of `u` when
`∫ u φ' = -∫ g φ` for every smooth compactly supported test function `φ`
supported in `(0, L)`. Mathlib has no Sobolev spaces, so the `W^{1,2}(0, L)`
notions below are built directly on this standard characterization. -/
def IsWeakDeriv1D (L : ℝ) (u g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Set.Ioo (0 : ℝ) L →
    ∫ x in Set.Ioo (0 : ℝ) L, u x * deriv φ x =
      -∫ x in Set.Ioo (0 : ℝ) L, g x * φ x

/-- Membership in the Sobolev space `W^{1,2}(0, L)`: `u ∈ L²` and `u` has a
weak derivative in `L²` in the sense of `IsWeakDeriv1D`. -/
def MemW12 (L : ℝ) (u : ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ∧
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ∧
      IsWeakDeriv1D L u g

/-- Weak solution of the free-boundary problem: `Ŝ` has a weak derivative `DŜ`
and `dS ∫ DŜ Dζ = ∫ (Λ - Ŝ) ζ - ∫ η ζ dμ` for every continuous
`ζ ∈ W^{1,2}(0, L)` with weak derivative `Dζ`, where the last integral is over
`[0, L]` against `μ`. The test functions are the continuous representatives of
their `W^{1,2}` classes (in one dimension `W^{1,2}(0, L)` embeds in
`C([0, L])`), so the integral against `μ` is well defined even when `μ` has
atoms; this is the source's "for any `ζ ∈ W^{1,2}(0, L)` (and so
`ζ ∈ C([0, L])`)" (Peng, Wang, Zhang and Zhou 2023, weak formulation from the
proof of Theorem 2.2). -/
def IsWeakFreeBoundarySolution (L dS Λ : ℝ) (Ŝ η : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  ∃ DŜ : ℝ → ℝ, MemLp DŜ 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ∧
    IsWeakDeriv1D L Ŝ DŜ ∧
    ∀ ζ Dζ : ℝ → ℝ, MemW12 L ζ → IsWeakDeriv1D L ζ Dζ →
      MemLp Dζ 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) →
      ContinuousOn ζ (Set.Icc (0 : ℝ) L) →
      dS * (∫ x in Set.Ioo (0 : ℝ) L, DŜ x * Dζ x) =
        (∫ x in Set.Ioo (0 : ℝ) L, (Λ - Ŝ x) * ζ x) -
          (∫ x in Set.Icc (0 : ℝ) L, η x * ζ x ∂μ)

/-- **Free-boundary limit of the diffusive SIS model with recruitment and
disease-induced death.** On `(0, L)` with Neumann boundary conditions, with
constant `Λ > 0` and positive Hölder continuous `β, γ, η` such that
`Λ > h = (γ + η) / β` everywhere on `[0, L]`: as `dI → 0`, along a subsequence
every endemic equilibrium `(S, I)` satisfies `S → Ŝ` uniformly on `[0, L]` and
`I → μ` weakly for a finite Radon measure `μ` supported on `[0, L]`, where
`Ŝ ∈ W^{1,2}(0, L)` weakly solves the free-boundary problem, the infection is
supported on the contact set `{Ŝ = h}` with positive mass there, `Ŝ` is
continuous with `hmin ≤ Ŝ ≤ h` and contains every highest-risk point in its
contact set, and `Ŝ > hmin` strictly between consecutive points of `Θ_h`.

The finiteness and support of `μ` and the `L²` witnesses for the weak
derivatives are the source's standard conditions, made explicit. Integrals
written `∫₀ᴸ · dx` are the set integrals over `(0, L)` (endpoints are
Lebesgue-null); integrals against `μ` are over `[0, L]` since `μ` may charge
the endpoints. The weak formulation quantifies over the continuous
representatives of the `W^{1,2}` test functions, as the source does ("for any
`ζ ∈ W^{1,2}(0, L)` (and so `ζ ∈ C([0, L])`)"), so the integral against `μ` is
well defined when `μ` has atoms.

Sources: R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, Novel spatial profiles of
some diffusive SIS epidemic models, J. Math. Biol. (2023),
https://doi.org/10.1007/s00285-023-02013-4; preprint arXiv:2301.01012.
Journal version: Theorem 1.2 (earlier result) and Theorem 2.2, equations
(2.3)-(2.8), with the weak formulation from the proof of Theorem 2.2 (in the
arXiv preprint equations (2.9)-(2.14) and (3.24)); the model is system
(1.4)-(1.6) of the arXiv preprint. -/
theorem_wanted exists_freeBoundary_limit
    (L Λ dS : ℝ) (hL : 0 < L) (hΛ : 0 < Λ) (hdS : 0 < dS)
    (β γ η : ℝ → ℝ)
    (hβpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < β x)
    (hγpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < γ x)
    (hηpos : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 < η x)
    (hβhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r β (Set.Icc (0 : ℝ) L))
    (hγhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r γ (Set.Icc (0 : ℝ) L))
    (hηhold : ∃ r C : NNReal, 0 < r ∧ HolderOnWith C r η (Set.Icc (0 : ℝ) L))
    (hΛh : ∀ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x < Λ)
    (hmin : ℝ)
    (hxmin : ∃ x ∈ Set.Icc (0 : ℝ) L, riskFunction β γ η x = hmin)
    (hmin_le : ∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ riskFunction β γ η x)
    (dI : ℕ → ℝ) (S I : ℕ → ℝ → ℝ)
    (hdIpos : ∀ n, 0 < dI n)
    (hdIlim : Tendsto dI atTop (𝓝 0))
    (hEE : ∀ n, IsEndemicEquilibrium L dS (dI n) Λ β γ η (S n) (I n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Ŝ : ℝ → ℝ) (μ : Measure ℝ),
        IsFiniteMeasure μ ∧
        μ ((Set.Icc (0 : ℝ) L)ᶜ) = 0 ∧
        MemW12 L Ŝ ∧
        IsWeakFreeBoundarySolution L dS Λ Ŝ η μ ∧
        TendstoUniformlyOn (fun n => S (φ n)) Ŝ atTop (Set.Icc (0 : ℝ) L) ∧
        (∀ ζ : ℝ → ℝ, ContinuousOn ζ (Set.Icc (0 : ℝ) L) →
          Tendsto (fun n => ∫ x in Set.Ioo (0 : ℝ) L, I (φ n) x * ζ x) atTop
            (𝓝 (∫ x in Set.Icc (0 : ℝ) L, ζ x ∂μ))) ∧
        μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x ≠ riskFunction β γ η x} = 0 ∧
        0 < μ {x ∈ Set.Icc (0 : ℝ) L | Ŝ x = riskFunction β γ η x} ∧
        ContinuousOn Ŝ (Set.Icc (0 : ℝ) L) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) L, hmin ≤ Ŝ x ∧ Ŝ x ≤ riskFunction β γ η x) ∧
        highRiskSet β γ η L hmin ⊆ {x | Ŝ x = riskFunction β γ η x} ∧
        ∀ x1 x2 : ℝ, x1 ∈ highRiskSet β γ η L hmin →
          x2 ∈ highRiskSet β γ η L hmin → x1 < x2 →
          (Set.Ioo x1 x2 ∩ highRiskSet β γ η L hmin = ∅) →
          ∀ x ∈ Set.Ioo x1 x2, hmin < Ŝ x

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
