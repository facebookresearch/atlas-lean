/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D

/-!
# Diffusive SIS model with recruitment: definitions

These are the definitions that the `theorem_wanted` statement
`exists_freeBoundary_limit` of
`WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted` uses,
moved here from that module so that its proof can import them from `Domains`:
the risk function and highest-risk set, the endemic equilibria, and the weak
free-boundary solutions. The one-dimensional `W^{1,2}` notions they build on
live in `MathlibExt.Analysis.FunctionSpaces.SobolevInterval1D`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- The risk function `h = (γ + η) / β` of the SIS model with recruitment and
disease-induced death (Peng, Wang, Zhang and Zhou 2023, Section 2). -/
noncomputable def riskFunction (β γ η : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (γ x + η x) / β x

/-- The set `{x ∈ [0, L] : h x = hmin}` of the points of `[0, L]` where the risk function
`h = (γ + η) / β` takes the value `hmin`; when `hmin` is the minimum of `h` on `[0, L]`, it is
the highest-risk set `Θ_h`. -/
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

/-- Weak solution of the free-boundary problem: `Ŝ` has a weak derivative `DŜ ∈ L²(0, L)`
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

end WantedExt.Biology.Epidemiology.SISRecruitmentFreeBoundaryWanted
