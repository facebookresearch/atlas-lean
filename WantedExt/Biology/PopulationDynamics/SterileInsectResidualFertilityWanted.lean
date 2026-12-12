/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Residual fertility threshold for sterile-male elimination

A stage-structured model of a pest population — larvae, pupae, males, and females single- or
double-mated with wild or sterile males — under continuous or periodic releases of sterile
males whose matings still leave a residual fertility `ε`. Two offspring numbers decide the
outcome: `R_W` for the wild population, and `ε R_S` for the sterile-mated females, whose being
below one is what makes extinction locally attracting, and above one what makes elimination
impossible however many sterile males are released.

The rates are constants, as in the source. The nine compartments are kept as separate
functions, and the distance to extinction is their sum, which on the nonnegative orthant is
equivalent to any norm.

## Source

Y. Dumont, "On the improvement of the sterile insect technique by entomopathogenic fungi:
impact of residual fertility and re-mating behaviour", *Bulletin of Mathematical Biology* 87(10)
(2025), 151, doi:10.1007/s11538-025-01529-8: systems (2), (3) and (13), Theorem 1.3 (quoted
there from Dumont and Oliva 2024), Lemma 1.4, Proposition 1.10, Theorem 1.13, Proposition 2.2
and Theorem 2.4.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.PopulationDynamics.SterileInsectResidualFertilityWanted

/-- The parameters of the model: development and mortality rates of the stages, fecundities of
the five mated-female classes, re-mating rates, competitiveness weights, the sex ratio, the
carrying capacity, the residual fertility and the mortality of sterile males. -/
structure Params where
  /-- Carrying capacity of the larval stage. -/
  K : ℝ
  /-- Transition rate from larvae to pupae. -/
  νL : ℝ
  /-- Mortality of larvae. -/
  μL : ℝ
  /-- Transition rate from pupae to adults. -/
  νP : ℝ
  /-- Mortality of pupae. -/
  μP : ℝ
  /-- Proportion of females among emerging adults. -/
  r : ℝ
  /-- Mortality of wild males. -/
  μM : ℝ
  /-- Mortality of sterile males. -/
  μS : ℝ
  /-- Fecundities of females mated once with a wild male, twice with wild males, once with a
  sterile male, twice with sterile males, and of the two mixed classes. -/
  bW : ℝ
  bWW : ℝ
  bS : ℝ
  bSS : ℝ
  bWS : ℝ
  bSW : ℝ
  /-- Re-mating rates of wild-mated and sterile-mated females. -/
  δ : ℝ
  δS : ℝ
  /-- Mortalities of the five mated-female classes. -/
  μF : ℝ
  μFWW : ℝ
  μFS : ℝ
  μFWS : ℝ
  μFSW : ℝ
  μFSS : ℝ
  /-- Competitiveness of sterile males at the first and at the second mating. -/
  γ₁ : ℝ
  γ₂ : ℝ
  /-- Residual fertility of sterile matings. -/
  ε : ℝ

/-- Every rate is positive, the carrying capacity is positive, the sex ratio lies in `(0, 1)`,
the competitiveness weights are positive and the residual fertility lies in `[0, 1]`. -/
structure Params.Valid (p : Params) : Prop where
  K_pos : 0 < p.K
  νL_pos : 0 < p.νL
  μL_pos : 0 < p.μL
  νP_pos : 0 < p.νP
  μP_pos : 0 < p.μP
  r_mem : p.r ∈ Ioo (0 : ℝ) 1
  μM_pos : 0 < p.μM
  μS_pos : 0 < p.μS
  bW_pos : 0 < p.bW
  bWW_nonneg : 0 ≤ p.bWW
  bS_pos : 0 < p.bS
  bSS_nonneg : 0 ≤ p.bSS
  bWS_nonneg : 0 ≤ p.bWS
  bSW_nonneg : 0 ≤ p.bSW
  δ_nonneg : 0 ≤ p.δ
  δS_nonneg : 0 ≤ p.δS
  μF_pos : 0 < p.μF
  μFWW_pos : 0 < p.μFWW
  μFS_pos : 0 < p.μFS
  μFWS_pos : 0 < p.μFWS
  μFSW_pos : 0 < p.μFSW
  μFSS_pos : 0 < p.μFSS
  γ₁_pos : 0 < p.γ₁
  γ₂_pos : 0 < p.γ₂
  ε_mem : p.ε ∈ Icc (0 : ℝ) 1

/-- The average number of female offspring of a female mated once, with fecundity `b`, re-mating
rate `d` and mortality `μ`: `N(b, d, μ) = r b / (μ + d) · νL/(νL + μL) · νP/(νP + μP)`. -/
noncomputable def offspring (p : Params) (b d μ : ℝ) : ℝ :=
  p.r * b / (μ + d) * (p.νL / (p.νL + p.μL)) * (p.νP / (p.νP + p.μP))

/-- The basic offspring number of the wild population. -/
noncomputable def RW (p : Params) : ℝ :=
  offspring p p.bW p.δ p.μF * (1 + p.bWW / p.bW * (p.δ / p.μFWW))

/-- The basic offspring number of the sterile-mated females. -/
noncomputable def RS (p : Params) : ℝ :=
  offspring p p.bS p.δS p.μFS * (1 + p.bSS / p.bS * (p.δS / p.μFSS))

/-- A solution of the wild model, system (3): larvae, pupae, wild males and females mated once
or twice with wild males, on `[0, ∞)`. -/
structure IsWildSolution (p : Params) (L P MW FW FWW : ℝ → ℝ) : Prop where
  hL : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L
    ((p.bW * FW t + p.bWW * FWW t) * (1 - L t / p.K) - (p.νL + p.μL) * L t) (Ici 0) t
  hP : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt P (p.νL * L t - (p.νP + p.μP) * P t) (Ici 0) t
  hMW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt MW ((1 - p.r) * p.νP * P t - p.μM * MW t) (Ici 0) t
  hFW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FW
    (p.r * p.νP * P t - (p.δ + p.μF) * FW t) (Ici 0) t
  hFWW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FWW (p.δ * FW t - p.μFWW * FWW t) (Ici 0) t

/-- The nine equations shared by the continuous and the impulsive model: the wild and mated
classes, given the sterile males `MS`. The shares of wild and sterile matings are
`M_W/(M_W + γ M_S)` and `γ M_S/(M_W + γ M_S)`, with `γ₁` at the first mating and `γ₂` at the
second. The derivative at `t` is taken within `dset t`: `Ici 0` for continuous releases, so
two-sided inside the half-line, and `Ici t`, the right derivative, for impulsive ones, whose
sterile level jumps at the release times. -/
structure IsPopulationSolution (p : Params) (dset : ℝ → Set ℝ)
    (L P MW FW FS FWW FWS FSW FSS MS : ℝ → ℝ) : Prop where
  hL : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt L
    ((p.bW * FW t + p.bWW * FWW t + p.bSW * FSW t + p.bWS * FWS t +
        p.ε * (p.bS * FS t + p.bSS * FSS t)) * (1 - L t / p.K) - (p.νL + p.μL) * L t) (dset t) t
  hP : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt P (p.νL * L t - (p.νP + p.μP) * P t) (dset t) t
  hMW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt MW ((1 - p.r) * p.νP * P t - p.μM * MW t) (dset t) t
  hFW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FW
    (p.r * p.νP * (MW t / (MW t + p.γ₁ * MS t)) * P t - (p.δ + p.μF) * FW t) (dset t) t
  hFS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FS
    (p.r * p.νP * (p.γ₁ * MS t / (MW t + p.γ₁ * MS t)) * P t - (p.δS + p.μFS) * FS t) (dset t) t
  hFWW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FWW
    (p.δ * (MW t / (MW t + p.γ₂ * MS t)) * FW t - p.μFWW * FWW t) (dset t) t
  hFWS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FWS
    (p.δ * (p.γ₂ * MS t / (MW t + p.γ₂ * MS t)) * FW t - p.μFWS * FWS t) (dset t) t
  hFSW : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FSW
    (p.δS * (MW t / (MW t + p.γ₂ * MS t)) * FS t - p.μFSW * FSW t) (dset t) t
  hFSS : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt FSS
    (p.δS * (p.γ₂ * MS t / (MW t + p.γ₂ * MS t)) * FS t - p.μFSS * FSS t) (dset t) t

/-- A solution of the full model with continuous releases, system (2): the nine equations with
the sterile males at their stationary level `M_S* = Λ/μ_S`. -/
def IsSolution (p : Params) (lam : ℝ) (L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ) : Prop :=
  IsPopulationSolution p (fun _ => Ici 0) L P MW FW FS FWW FWS FSW FSS (fun _ => lam / p.μS)

/-- The level of sterile males under periodic releases of `τ Λ_per` every `τ` days, in its
periodic regime: it decays from `τ Λ_per / (1 - e^{-μ_S τ})` just after a release. -/
noncomputable def msPer (p : Params) (τ lamPer t : ℝ) : ℝ :=
  τ * lamPer / (1 - Real.exp (-(p.μS * τ))) *
    Real.exp (-(p.μS * (t - ⌊t / τ⌋ * τ)))

/-- A solution of the impulsive model, system (13), in its periodic regime: the nine equations
with the sterile males at the level `msPer`, with right derivatives — the level is
right-continuous and jumps at the release times — and every component continuous on
`[0, ∞)`. -/
structure IsImpulsiveSolution (p : Params) (τ lamPer : ℝ)
    (L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ) : Prop where
  population : IsPopulationSolution p (fun t => Ici t) L P MW FW FS FWW FWS FSW FSS
    (msPer p τ lamPer)
  continuous : ∀ X ∈ [L, P, MW, FW, FS, FWW, FWS, FSW, FSS], ContinuousOn X (Ici 0)

/-- The sum of the nine compartments, the distance to the extinction state on the nonnegative
orthant. -/
noncomputable def size (L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ) (t : ℝ) : ℝ :=
  L t + P t + MW t + FW t + FS t + FWW t + FWS t + FSW t + FSS t

/-- The states of the full model are nonnegative, and the larvae stay under the carrying
capacity: the invariant set `E₉` of the source. -/
def InRegion (p : Params) (L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), 0 ≤ L t ∧ L t ≤ p.K ∧ 0 ≤ P t ∧ 0 ≤ MW t ∧ 0 ≤ FW t ∧ 0 ≤ FS t ∧
    0 ≤ FWW t ∧ 0 ≤ FWS t ∧ 0 ≤ FSW t ∧ 0 ≤ FSS t

/-- Extinction is stable for the model with release rate `Λ`: solutions that start close to the
extinction state stay close to it. -/
def ExtinctionStable (p : Params) (lam : ℝ) : Prop :=
  ∀ η > 0, ∃ d > 0, ∀ L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ,
    IsSolution p lam L P MW FW FS FWW FWS FSW FSS →
    InRegion p L P MW FW FS FWW FWS FSW FSS →
    size L P MW FW FS FWW FWS FSW FSS 0 < d →
      ∀ t ∈ Ici (0 : ℝ), size L P MW FW FS FWW FWS FSW FSS t < η

/-- Extinction is locally asymptotically stable: stable, and solutions that start close enough
to it converge to it. -/
def ExtinctionLAS (p : Params) (lam : ℝ) : Prop :=
  ExtinctionStable p lam ∧ ∃ d > 0, ∀ L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ,
    IsSolution p lam L P MW FW FS FWW FWS FSW FSS →
    InRegion p L P MW FW FS FWW FWS FSW FSS →
    size L P MW FW FS FWW FWS FSW FSS 0 < d →
      Tendsto (size L P MW FW FS FWW FWS FSW FSS) atTop (𝓝 0)

/-- Extinction is globally asymptotically stable on the invariant region. -/
def ExtinctionGAS (p : Params) (lam : ℝ) : Prop :=
  ExtinctionStable p lam ∧ ∀ L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ,
    IsSolution p lam L P MW FW FS FWW FWS FSW FSS →
    InRegion p L P MW FW FS FWW FWS FSW FSS →
      Tendsto (size L P MW FW FS FWW FWS FSW FSS) atTop (𝓝 0)

/-- A positive steady state of the model with release rate `Λ`: a constant solution inside the
invariant region whose wild part does not vanish. This is the source's `E* > 0`: with no
re-mating some mated classes are empty at every steady state, so positivity is asked of the
state as a whole, not of each coordinate. -/
def HasPositiveSteadyState (p : Params) (lam : ℝ) : Prop :=
  ∃ L P MW FW FS FWW FWS FSW FSS : ℝ,
    IsSolution p lam (fun _ => L) (fun _ => P) (fun _ => MW) (fun _ => FW) (fun _ => FS)
      (fun _ => FWW) (fun _ => FWS) (fun _ => FSW) (fun _ => FSS) ∧
    InRegion p (fun _ => L) (fun _ => P) (fun _ => MW) (fun _ => FW) (fun _ => FS)
      (fun _ => FWW) (fun _ => FWS) (fun _ => FSW) (fun _ => FSS) ∧
    (0 < L ∨ 0 < P ∨ 0 < FW ∨ 0 < FS)

/-- `Λ_crit` is the critical release rate of Proposition 1.10: no positive steady state above
it, one below it. -/
def IsCriticalRate (p : Params) (lamCrit : ℝ) : Prop :=
  0 < lamCrit ∧ (∀ lam > lamCrit, ¬ HasPositiveSteadyState p lam) ∧
    ∀ lam ∈ Ioo (0 : ℝ) lamCrit, HasPositiveSteadyState p lam

/-- **The wild population without releases** (Theorem 1.3 of the source, quoted there from
Dumont and Oliva 2024). For the wild model, system (3), if `R_W ≤ 1` every nonnegative solution with
larvae under the carrying capacity converges to the extinction state, and if `R_W > 1` the
positive equilibrium with `L* = (1 - 1/R_W) K` exists, with the stages and mated classes the
source gives, and every such solution that is not degenerate converges to it. What is stated
here is the convergence, not the stability half of global asymptotic stability. The source
states this for system (3), citing Dumont and Oliva (2024).

Source: Dumont, Bull. Math. Biol. 87 (2025) 151, Theorem 1.3 and Eq. (6). -/
theorem_wanted wild_population_threshold (p : Params) (hp : p.Valid) :
    (RW p ≤ 1 → ∀ L P MW FW FWW : ℝ → ℝ, IsWildSolution p L P MW FW FWW →
        (∀ t ∈ Ici (0 : ℝ), 0 ≤ L t ∧ L t ≤ p.K ∧ 0 ≤ P t ∧ 0 ≤ MW t ∧ 0 ≤ FW t ∧ 0 ≤ FWW t) →
        Tendsto (fun t => L t + P t + MW t + FW t + FWW t) atTop (𝓝 0)) ∧
      (1 < RW p →
        (∃ Lstar Pstar Mstar FWstar FWWstar : ℝ,
          Lstar = (1 - 1 / RW p) * p.K ∧
          Pstar = p.νL / (p.νP + p.μP) * Lstar ∧
          Mstar = (1 - p.r) * p.νP / p.μM * (p.νL / (p.νP + p.μP)) * Lstar ∧
          FWstar = p.r * p.νP / (p.δ + p.μF) * (p.νL / (p.νP + p.μP)) * Lstar ∧
          FWWstar = p.δ / p.μFWW * FWstar ∧
          IsWildSolution p (fun _ => Lstar) (fun _ => Pstar) (fun _ => Mstar)
            (fun _ => FWstar) (fun _ => FWWstar) ∧
          ∀ L P MW FW FWW : ℝ → ℝ, IsWildSolution p L P MW FW FWW →
            (∀ t ∈ Ici (0 : ℝ), 0 ≤ L t ∧ L t ≤ p.K ∧ 0 ≤ P t ∧ 0 ≤ MW t ∧ 0 ≤ FW t ∧
              0 ≤ FWW t) →
            ¬ (L 0 = 0 ∧ P 0 = 0 ∧ FW 0 = 0 ∧ FWW 0 = 0) →
              Tendsto (fun t => |L t - Lstar| + |P t - Pstar| + |MW t - Mstar| +
                |FW t - FWstar| + |FWW t - FWWstar|) atTop (𝓝 0)))

/-- **The residual fertility threshold** (Lemma 1.4 of the source). With wild offspring number
above one, extinction under continuous releases is locally asymptotically stable for every
positive release rate when the residual fertility is below `1/R_S`, and unstable when
`ε R_S > 1`: below the threshold the releases create a strong Allee effect, above it local
elimination is impossible however many sterile males are released.

Source: Dumont, Bull. Math. Biol. 87 (2025) 151, Lemma 1.4. -/
theorem_wanted residual_fertility_threshold (p : Params) (hp : p.Valid) (hW : 1 < RW p) :
    (p.ε * RS p < 1 → ∀ lam > 0, ExtinctionLAS p lam) ∧
      (1 < p.ε * RS p → ∀ lam > 0, ¬ ExtinctionStable p lam)

/-- **The steady states under continuous releases** (Proposition 1.10 of the source). With
`R_W > 1`: if `ε R_S > 1` a positive steady state exists whatever the release rate; if
`ε R_S = 1` there is a rate above which none exists and below which one does; and if
`ε R_S < 1` there is a critical rate in the sense of `IsCriticalRate`, with a positive steady
state at the rate itself.

Source: Dumont, Bull. Math. Biol. 87 (2025) 151, Proposition 1.10. -/
theorem_wanted steady_states_under_continuous_releases (p : Params) (hp : p.Valid)
    (hW : 1 < RW p) :
    (1 < p.ε * RS p → ∀ lam > 0, HasPositiveSteadyState p lam) ∧
      (p.ε * RS p = 1 → ∃ lamStar > 0, (∀ lam ≥ lamStar, ¬ HasPositiveSteadyState p lam) ∧
        ∀ lam ∈ Ico (0 : ℝ) lamStar, HasPositiveSteadyState p lam) ∧
      (p.ε * RS p < 1 → ∃ lamCrit, IsCriticalRate p lamCrit ∧
        HasPositiveSteadyState p lamCrit)

/-- **Elimination above the critical release rate** (Theorem 1.13 of the source). With
`R_W > 1` and `ε R_S < 1`, extinction is globally asymptotically stable at every release rate
that admits no positive steady state, which by Proposition 1.10 is every rate above the
critical one.

Source: Dumont, Bull. Math. Biol. 87 (2025) 151, Theorem 1.13, with Proposition 1.10. -/
theorem_wanted elimination_above_critical_release_rate (p : Params) (hp : p.Valid)
    (hW : 1 < RW p) (hε : p.ε * RS p < 1) :
    ∀ lam > 0, ¬ HasPositiveSteadyState p lam → ExtinctionGAS p lam

/-- **Periodic releases** (Propositions 2.2 and 2.3 and Theorem 2.4 of the source). For
releases of `τ Λ_per` sterile males every `τ` days, with `R_W > 1` and `ε R_S < 1`: there is a
rate `Λ_U` above which, after the correction `(e^{μ_S τ} - 1)/(τ μ_S)`, extinction attracts
every solution of the impulsive system; and with `Λ_crit` the critical rate of continuous
releases, if `0 < τ Λ_per ≤ (1 - e^{-μ_S τ})/μ_S · Λ_crit` the impulsive system has a positive
`τ`-periodic solution.

With `Λ_U` existentially quantified, the first part says that extinction attracts every
solution once the release rate is large enough. The source's `Λ_U` is the critical rate of its
auxiliary autonomous system (U), which is not written out here; of the periodic critical rate itself the source writes only that it exists
and that `(1 - e^{-μ_S τ})/(τ μ_S) Λ_crit ≤ Λ_per^crit ≤ (e^{μ_S τ} - 1)/(τ μ_S) Λ_crit`, a
deduction it does not prove.

Source: Dumont, Bull. Math. Biol. 87 (2025) 151, Proposition 2.2, Proposition 2.3 and
Theorem 2.4. -/
theorem_wanted periodic_releases (p : Params) (hp : p.Valid) (hW : 1 < RW p)
    (hε : p.ε * RS p < 1) (τ : ℝ) (hτ : 0 < τ)
    (lamCrit : ℝ) (hcrit : IsCriticalRate p lamCrit) :
    (∃ lamU > 0, ∀ lamPer > (Real.exp (p.μS * τ) - 1) / (τ * p.μS) * lamU,
      ∀ L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ,
        IsImpulsiveSolution p τ lamPer L P MW FW FS FWW FWS FSW FSS →
        InRegion p L P MW FW FS FWW FWS FSW FSS →
          Tendsto (size L P MW FW FS FWW FWS FSW FSS) atTop (𝓝 0)) ∧
    ∀ lamPer, 0 < τ * lamPer → τ * lamPer ≤ (1 - Real.exp (-(p.μS * τ))) / p.μS * lamCrit →
      ∃ L P MW FW FS FWW FWS FSW FSS : ℝ → ℝ,
        IsImpulsiveSolution p τ lamPer L P MW FW FS FWW FWS FSW FSS ∧
        InRegion p L P MW FW FS FWW FWS FSW FSS ∧
        (∀ t ∈ Ici (0 : ℝ), 0 < size L P MW FW FS FWW FWS FSW FSS t) ∧
        ∀ t ∈ Ici (0 : ℝ), L (t + τ) = L t ∧ P (t + τ) = P t ∧ MW (t + τ) = MW t ∧
          FW (t + τ) = FW t ∧ FS (t + τ) = FS t ∧ FWW (t + τ) = FWW t ∧
          FWS (t + τ) = FWS t ∧ FSW (t + τ) = FSW t ∧ FSS (t + τ) = FSS t

end WantedExt.Biology.PopulationDynamics.SterileInsectResidualFertilityWanted
