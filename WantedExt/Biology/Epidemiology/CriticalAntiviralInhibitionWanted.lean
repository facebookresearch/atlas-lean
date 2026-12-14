/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr

/-! # Critical antiviral inhibition and the viral peak -/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.CriticalAntiviralInhibitionWanted

open Set

/-- Parameters of the target-cell-limited infection model: the infection rate `beta`, the death
rate `delta` of infected cells, the viral replication rate `p` and the viral clearance rate `c`.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eqs. (2.1)-(2.2), https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
structure Params where
  /-- Infection rate of target cells by free virus. -/
  beta : ℝ
  /-- Death rate of infected cells. -/
  delta : ℝ
  /-- Viral replication rate of infected cells. -/
  p : ℝ
  /-- Clearance rate of free virus. -/
  c : ℝ

/-- The parameter conditions of the model: all four rates are positive.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eqs. (2.1)-(2.2), https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
structure ParamHyps (P : Params) : Prop where
  /-- The infection rate is positive. -/
  hbeta : 0 < P.beta
  /-- The death rate of infected cells is positive. -/
  hdelta : 0 < P.delta
  /-- The replication rate is positive. -/
  hp : 0 < P.p
  /-- The viral clearance rate is positive. -/
  hc : 0 < P.c

/-- `U_c = c δ / (β p)`, the critical number of target cells: the untreated virus grows while
the target cells are above it and decays below it.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Definition 3, https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
noncomputable def criticalCells (P : Params) : ℝ := P.c * P.delta / (P.beta * P.p)

/-- `R = u p (1 - η_p) β (1 - η_β) / (c δ)`, the within-host reproduction number at target-cell
level `u` under the inhibition `etaB` of infection and `etaP` of replication: the number of
infected cells produced by one infected cell over its life span.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Definition 2 and Eq. (3.1), https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
noncomputable def reproduction (P : Params) (etaB etaP u : ℝ) : ℝ :=
  u * (P.p * (1 - etaP)) * (P.beta * (1 - etaB)) / (P.c * P.delta)

/-- `η^c = 1 - c δ / (u β p)`, the critical inhibition at target-cell level `u`: the inhibition
that brings the within-host reproduction number down to `1`, the same value for an inhibition of
infection and one of replication.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eqs. (3.2)-(3.3), https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
noncomputable def criticalInhibition (P : Params) (u : ℝ) : ℝ :=
  1 - P.c * P.delta / (u * P.beta * P.p)

/-- `IsFullRun P etaB etaP tTr U I V` says that the target cells `U`, the infected cells `I` and
the virus `V` solve the target-cell-limited model
`U' = -β (1 - η_β(t)) U V`, `I' = β (1 - η_β(t)) U V - δ I`, `V' = p (1 - η_p(t)) I - c V`
on `[0, ∞)`, where the inhibitions `η_β(t)` and `η_p(t)` of infection and of replication are
`0` before the treatment time `tTr` and the constants `etaB` and `etaP` from `tTr` on. The
derivatives are one-sided at `0` and at `tTr`, where the right-hand sides jump.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eqs. (2.1)-(2.2), https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
def IsFullRun (P : Params) (etaB etaP tTr : ℝ) (U I V : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 tTr,
      HasDerivWithinAt U (-P.beta * U t * V t) (Icc 0 tTr) t ∧
      HasDerivWithinAt I (P.beta * U t * V t - P.delta * I t) (Icc 0 tTr) t ∧
      HasDerivWithinAt V (P.p * I t - P.c * V t) (Icc 0 tTr) t) ∧
    ∀ t ∈ Ici tTr,
      HasDerivWithinAt U (-(P.beta * (1 - etaB)) * U t * V t) (Ici tTr) t ∧
      HasDerivWithinAt I (P.beta * (1 - etaB) * U t * V t - P.delta * I t) (Ici tTr) t ∧
      HasDerivWithinAt V (P.p * (1 - etaP) * I t - P.c * V t) (Ici tTr) t

/-- `IsQssRun P etaB etaP tTr U V` says that `(U, V)` solves the quasi-steady-state
approximation of the model on `[0, ∞)`: with the virus in quasi-steady state, `I` is
`c V / (p (1 - η_p(t)))`, and the infected-cell equation becomes `V' = (R(t) - 1) δ V` with
`R(t)` the within-host reproduction number at `U(t)` under the inhibitions in force, while
`U' = -β (1 - η_β(t)) U V` is unchanged. The inhibitions are `0` before the treatment time
`tTr` and the constants `etaB` and `etaP` from `tTr` on, and the derivatives are one-sided at
`0` and at `tTr`.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Appendix A.2 and the proof of Theorem 3.1, https://doi.org/10.1016/j.arcontrol.2021.05.001;
the source prints the quasi-steady relation as `I ≈ (c/p) V` for the untreated case, and the
factor `1 - η_p` is what carries it over to an inhibition of replication. -/
def IsQssRun (P : Params) (etaB etaP tTr : ℝ) (U V : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 tTr,
      HasDerivWithinAt U (-P.beta * U t * V t) (Icc 0 tTr) t ∧
      HasDerivWithinAt V ((reproduction P 0 0 (U t) - 1) * P.delta * V t) (Icc 0 tTr) t) ∧
    ∀ t ∈ Ici tTr,
      HasDerivWithinAt U (-(P.beta * (1 - etaB)) * U t * V t) (Ici tTr) t ∧
      HasDerivWithinAt V ((reproduction P etaB etaP (U t) - 1) * P.delta * V t) (Ici tTr) t

/-- `IsTreatedRun P U₀ V₀ onBeta eta tTr U V` says that `(U, V)` is the quasi-steady-state run
that agrees with the untreated run `(U₀, V₀)` at the treatment time `tTr` and carries the single
inhibition `eta`, of infection when `onBeta` is `true` and of replication otherwise.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eq. (2.2) and Theorem 3.1, which treats one inhibition at a time,
https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
def IsTreatedRun (P : Params) (U₀ V₀ : ℝ → ℝ) (onBeta : Bool) (eta tTr : ℝ)
    (U V : ℝ → ℝ) : Prop :=
  IsQssRun P (if onBeta then eta else 0) (if onBeta then 0 else eta) tTr U V ∧
    U tTr = U₀ tTr ∧ V tTr = V₀ tTr

/-- **Critical antiviral inhibition and the viral peak.** In the target-cell-limited infection
model with an antiviral treatment started at `t_tr`, the critical inhibition
`η^c(t_tr) = 1 - c δ / (U(t_tr) β p)` is the inhibition, of infection or of replication alike,
that brings the within-host reproduction number `R(t_tr)` down to `1`; it increases with the
target cells available at the treatment time, hence decreases as treatment is delayed, and
vanishes at the untreated peak. For the quasi-steady-state approximation, with the treatment
started while the untreated virus is increasing, that is at `t_tr` between the local minimum
`ť_V` of the untreated virus and its peak `t̂_V`, and with one inhibition `η` at a time:

1. a super-critical treatment, `η > η^c(t_tr)`, makes the virus peak at `t_tr` itself and fall
   strictly afterwards, so it is effective;
2. of two super-critical treatments, `η^c(t_tr) < η₁ < η₂`, the stronger leaves the lower viral
   load on some interval `(t_tr, t*]`;
3. a sub-critical treatment, `η < η^c(t_tr)`, lets the virus peak at some `t̂_{V,tr} > t_tr`,
   and for each positive sub-critical `η` there is an early-treatment time `t_e` such that
   treatments started in `(ť_V, t_e]` peak after the untreated peak, so they are ineffective;
4. of two positive sub-critical treatments, `η₁ < η₂ < η^c(t_tr)`, started in `(ť_V, t_e]`, both
   peak after the untreated peak and the stronger one peaks later still.

The untreated local minimum `ť_V` and peak `t̂_V > ť_V`, which the source's earlier work
establishes for target cells above the critical number `U_c = c δ / (β p)`, no infected cells
and some virus at time `0`, are hypotheses here, as is the peak `t̂_V` of the untreated
quasi-steady-state run, which is where its reproduction number reaches `1`; the
quasi-steady-state run starts from the same target cells and virus as the full one. A treatment
of strength `0` is excluded from items 3 and 4, where it would leave the peak unchanged rather
than delay it. The source writes the early-treatment time as `t_e(η_p, t_tr)` and then restricts
`t_tr` to `(ť_V, t_e]`, so it is read here as depending on the inhibition alone. Effective and
ineffective are the source's Definition 4: the treated virus peaks before, respectively not
before, the untreated peak.

Source: P. Abuin, A. Anderson, A. Ferramosca, E. A. Hernandez-Vargas, A. H. González,
"Dynamical characterization of antiviral effects in COVID-19", Annual Reviews in Control (2021),
Eqs. (2.1)-(2.2), (3.1)-(3.3), Definition 4, Theorem 3.1 and Appendix A,
https://doi.org/10.1016/j.arcontrol.2021.05.001. -/
public theorem_wanted critical_inhibition_and_the_viral_peak
    (P : Params) (hP : ParamHyps P) (Uf If Vf U₀ V₀ : ℝ → ℝ) (tCheck tPeakFull tHat : ℝ)
    (hfull : IsFullRun P 0 0 0 Uf If Vf) (hUf : criticalCells P < Uf 0) (hIf : If 0 = 0)
    (hVf : 0 < Vf 0) (hCheck : 0 < tCheck) (hMin : IsLocalMin Vf tCheck)
    (hMax : IsLocalMax Vf tPeakFull) (hFullOrder : tCheck < tPeakFull)
    (hqss : IsQssRun P 0 0 0 U₀ V₀) (hU₀ : U₀ 0 = Uf 0) (hV₀ : V₀ 0 = Vf 0)
    (hHat : IsMaxOn V₀ (Ici 0) tHat) (hWindow : tCheck < tHat) :
    (∀ u, 0 < u → ∀ eta,
        (reproduction P eta 0 u = 1 ↔ eta = criticalInhibition P u) ∧
        (reproduction P 0 eta u = 1 ↔ eta = criticalInhibition P u)) ∧
    StrictMonoOn (criticalInhibition P) (Ioi 0) ∧
    StrictAntiOn (fun t => criticalInhibition P (U₀ t)) (Icc 0 tHat) ∧
    criticalInhibition P (U₀ tHat) = 0 ∧
    (∀ tTr ∈ Ioo tCheck tHat, ∀ (onBeta : Bool) (eta : ℝ), eta < 1 →
        criticalInhibition P (U₀ tTr) < eta →
        ∀ U V, IsTreatedRun P U₀ V₀ onBeta eta tTr U V →
          IsMaxOn V (Ici 0) tTr ∧ StrictAntiOn V (Ici tTr)) ∧
    (∀ tTr ∈ Ioo tCheck tHat, ∀ (onBeta : Bool) (eta₁ eta₂ : ℝ), eta₂ < 1 →
        criticalInhibition P (U₀ tTr) < eta₁ → eta₁ < eta₂ →
        ∀ U₁ V₁ U₂ V₂, IsTreatedRun P U₀ V₀ onBeta eta₁ tTr U₁ V₁ →
          IsTreatedRun P U₀ V₀ onBeta eta₂ tTr U₂ V₂ →
          ∃ tStar, tTr < tStar ∧ ∀ t ∈ Ioc tTr tStar, V₂ t < V₁ t) ∧
    (∀ tTr ∈ Ioo tCheck tHat, ∀ (onBeta : Bool) (eta : ℝ), 0 ≤ eta →
        eta < criticalInhibition P (U₀ tTr) →
        ∀ U V, IsTreatedRun P U₀ V₀ onBeta eta tTr U V →
          ∃ tPeak, tTr < tPeak ∧ IsMaxOn V (Ici tTr) tPeak) ∧
    (∀ (onBeta : Bool) (eta : ℝ), eta ∈ Ioo (0 : ℝ) 1 →
        ∃ te ∈ Ioo tCheck tHat, ∀ tTr ∈ Ioc tCheck te,
          eta < criticalInhibition P (U₀ tTr) →
          ∀ U V tPeak, IsTreatedRun P U₀ V₀ onBeta eta tTr U V →
            IsMaxOn V (Ici tTr) tPeak → tHat < tPeak) ∧
    (∀ (onBeta : Bool) (eta₁ eta₂ : ℝ), eta₁ ∈ Ioo (0 : ℝ) 1 → eta₂ ∈ Ioo (0 : ℝ) 1 →
        eta₁ < eta₂ →
        ∃ te ∈ Ioo tCheck tHat, ∀ tTr ∈ Ioc tCheck te,
          eta₂ < criticalInhibition P (U₀ tTr) →
          ∀ U₁ V₁ U₂ V₂ tPeak₁ tPeak₂, IsTreatedRun P U₀ V₀ onBeta eta₁ tTr U₁ V₁ →
            IsTreatedRun P U₀ V₀ onBeta eta₂ tTr U₂ V₂ →
            IsMaxOn V₁ (Ici tTr) tPeak₁ → IsMaxOn V₂ (Ici tTr) tPeak₂ →
            tHat < tPeak₁ ∧ tPeak₁ < tPeak₂)

end WantedExt.Biology.Epidemiology.CriticalAntiviralInhibitionWanted
