/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-! # Whole-body potassium homeostasis with feedback and feedforward controls -/

@[expose] public section

namespace WantedExt.Biology.WholeBodyPotassiumWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

/-- Piecewise continuity on nonnegative time: finitely many breaks on each compact
interval, with finite one-sided limits. Values at the breaks may differ from the limits. -/
def PiecewiseContinuousInput (f : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ breaks : Finset ℝ,
    ContinuousOn f (Set.Icc 0 T \ (↑breaks : Set ℝ)) ∧
    (∀ t ∈ Set.Ico 0 T, ∃ r : ℝ, Tendsto f (𝓝[Set.Ioi t] t) (𝓝 r)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∃ l : ℝ, Tendsto f (𝓝[Set.Iio t] t) (𝓝 l))

/-- Fixed real parameters with precisely the model's sign restrictions. -/
structure Parameters where
  vPl : ℝ
  vInt : ℝ
  vIC : ℝ
  kGut : ℝ
  pECF : ℝ
  pTrans : ℝ
  vMax : ℝ
  kM : ℝ
  phiGFR : ℝ
  tAl : ℝ
  aDt : ℝ
  aCdS : ℝ
  bDt : ℝ
  bCdS : ℝ
  phiDtEq : ℝ
  phiCdEq : ℝ
  phiInSS : ℝ
  aCd : ℝ
  aIn : ℝ
  kICBase : ℝ
  vPl_pos : 0 < vPl
  vInt_pos : 0 < vInt
  vIC_pos : 0 < vIC
  kGut_pos : 0 < kGut
  pECF_pos : 0 < pECF
  pTrans_pos : 0 < pTrans
  vMax_pos : 0 < vMax
  kM_pos : 0 < kM
  phiGFR_pos : 0 < phiGFR
  tAl_pos : 0 < tAl
  aDt_pos : 0 < aDt
  aCdS_pos : 0 < aCdS
  bDt_pos : 0 < bDt
  bCdS_pos : 0 < bCdS
  phiDtEq_nonneg : 0 ≤ phiDtEq
  phiCdEq_nonneg : 0 ≤ phiCdEq
  phiInSS_nonneg : 0 ≤ phiInSS

/-- Four potassium amounts and normalized aldosterone; insulin is a prescribed input. -/
structure State where
  mGut : ℝ
  mPl : ℝ
  mInt : ℝ
  mIC : ℝ
  nAl : ℝ

/-- The baseline and three alternative muscle–kidney cross-talk models. -/
inductive Variant
  | baseline
  | distalSecretion
  | collectingSecretion
  | collectingReabsorption

/-- Concentrations, controls, and each intermediate internal and renal flow. -/
structure Flows where
  kPl : ℝ
  kInt : ℝ
  kIC : ℝ
  kECF : ℝ
  cAl : ℝ
  nAls : ℝ
  rhoAl : ℝ
  gammaAl : ℝ
  lambdaAl : ℝ
  mGutSS : ℝ
  gammaIn : ℝ
  omega : ℝ
  phiECF : ℝ
  phiECtoIC : ℝ
  phiICtoEC : ℝ
  phiFil : ℝ
  phiProx : ℝ
  phiMd : ℝ
  phiDt : ℝ
  phiDtK : ℝ
  phiCd : ℝ
  phiCdR : ℝ
  phiUK : ℝ

/-- Exact algebraic laws; each variant changes only its designated renal law. -/
structure FlowLaws (p : Parameters) (insulin : ℝ) (v : Variant)
    (x : State) (f : Flows) : Prop where
  plasma_concentration : f.kPl = x.mPl / p.vPl
  interstitial_concentration : f.kInt = x.mInt / p.vInt
  intracellular_concentration : f.kIC = x.mIC / p.vIC
  extracellular_concentration : f.kECF = (x.mPl + x.mInt) / (p.vPl + p.vInt)
  aldosterone_concentration : f.cAl = 85 * x.nAl
  aldosterone_target : f.nAls = max 0 ((f.kECF / 144) / 0.00972 - 2)
  aldosterone_uptake : f.rhoAl = (66.4 + 0.273 * f.cAl) / 89.6050
  aldosterone_distal : f.gammaAl = p.aDt * Real.rpow f.cAl p.bDt
  aldosterone_collecting : f.lambdaAl = p.aCdS * Real.rpow f.cAl p.bCdS
  reference_gut : f.mGutSS = 0.9 * p.phiInSS / p.kGut
  gut_feedforward : f.gammaIn = max 1 (p.aIn * (x.mGut - f.mGutSS) + 1)
  cross_talk : f.omega = max 0
    ((match v with
      | .baseline => 0
      | .collectingReabsorption => -0.1
      | _ => 0.1) * (f.kIC - p.kICBase) + 1)
  diffusion : f.phiECF = p.pECF * (f.kPl - f.kInt)
  cellular_uptake : f.phiECtoIC = f.rhoAl * insulin * mmRate p.vMax p.kM f.kInt
  cellular_leak : f.phiICtoEC = p.pTrans * (f.kIC - f.kInt)
  filtered_load : f.phiFil = p.phiGFR * f.kPl
  proximal_reabsorption : f.phiProx = 0.92 * f.phiFil
  macula_densa : f.phiMd = f.phiFil - f.phiProx
  distal_secretion : f.phiDt = p.phiDtEq * f.gammaAl * f.gammaIn *
    (match v with | .distalSecretion => f.omega | _ => 1)
  distal_outflow : f.phiDtK = f.phiMd + f.phiDt
  collecting_secretion : f.phiCd = p.phiCdEq * f.lambdaAl *
    (match v with | .collectingSecretion => f.omega | _ => 1)
  collecting_reabsorption : f.phiCdR = p.aCd * f.phiDtK *
    (match v with | .collectingReabsorption => f.omega | _ => 1)
  urinary_excretion : f.phiUK = f.phiDtK + f.phiCd - f.phiCdR

/-- The four amount balances and aldosterone relaxation rate. -/
structure BalanceLaws (p : Parameters) (intake : ℝ) (x : State)
    (f : Flows) (dx : State) : Prop where
  gut : dx.mGut = 0.9 * intake - p.kGut * x.mGut
  plasma : dx.mPl = p.kGut * x.mGut - f.phiECF - f.phiUK
  interstitial : dx.mInt = f.phiECF - f.phiECtoIC + f.phiICtoEC
  intracellular : dx.mIC = f.phiECtoIC - f.phiICtoEC
  aldosterone : dx.nAl = (f.nAls - x.nAl) / p.tAl

/-- A specified vector field and its intermediate flows, without a chosen trajectory. -/
structure Model (p : Parameters) (intake insulin : ℝ → ℝ) where
  flows : Variant → ℝ → State → Flows
  rhs : Variant → ℝ → State → State
  flow_laws : ∀ v t x, FlowLaws p (insulin t) v x (flows v t x)
  balance_laws : ∀ v t x, BalanceLaws p (intake t) x (flows v t x) (rhs v t x)

/-- A continuous, piecewise classical trajectory in the stated domain. The ODE is
required at positive times where both inputs are continuous, allowing input jumps.
This predicate does not assert existence or invariance of the domain. -/
def IsSolution (p : Parameters) (intake insulin : ℝ → ℝ)
    (model : Model p intake insulin) (v : Variant) (x : ℝ → State) : Prop :=
  (∀ t ∈ Set.Ici 0, 0 ≤ (x t).mInt / p.vInt ∧ 0 ≤ (x t).nAl) ∧
  ContinuousOn (fun t => (x t).mGut) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mPl) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mInt) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mIC) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).nAl) (Set.Ici 0) ∧
  ∀ t : ℝ, 0 < t → ContinuousAt intake t → ContinuousAt insulin t →
    HasDerivAt (fun s => (x s).mGut) (model.rhs v t (x t)).mGut t ∧
    HasDerivAt (fun s => (x s).mPl) (model.rhs v t (x t)).mPl t ∧
    HasDerivAt (fun s => (x s).mInt) (model.rhs v t (x t)).mInt t ∧
    HasDerivAt (fun s => (x s).mIC) (model.rhs v t (x t)).mIC t ∧
    HasDerivAt (fun s => (x s).nAl) (model.rhs v t (x t)).nAl t

/-- Whole-body potassium homeostasis with aldosterone feedback, gut feedforward,
and prescribed insulin modulation of Michaelis–Menten uptake. For fixed parameters
with the page's sign restrictions and nonnegative piecewise-continuous intake and
positive piecewise-continuous insulin, the requested data specify the five-state
vector field, all intermediate flows, and the baseline and three alternative
cross-talk laws. Piecewise continuity means local finite breaks with finite
one-sided limits; `IsSolution` imposes the balances away from input jumps and only
the state restrictions `K_int ≥ 0` and `N_al ≥ 0`. No trajectory, invariance,
existence, uniqueness, or convergence assertion is included.

Source: M. M. Stadt, J. Leete, S. Devinyak and A. T. Layton,
"A mathematical model of potassium homeostasis: effect of feedforward and feedback
controls", PLoS Computational Biology 18(12), e1010607 (2022),
https://doi.org/10.1371/journal.pcbi.1010607; published article deposited as
PMC9812337, Materials and methods, Eqs. (1)–(24), (27)–(31), and Table 1. -/
public def_wanted whole_body_potassium_model
    (p : Parameters) (intake insulin : ℝ → ℝ)
    (hIntake : PiecewiseContinuousInput intake)
    (hIntake_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ intake t)
    (hInsulin : PiecewiseContinuousInput insulin)
    (hInsulin_pos : ∀ t : ℝ, 0 ≤ t → 0 < insulin t) :
    Model p intake insulin

end WantedExt.Biology.WholeBodyPotassiumWanted
