/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-!
# Whole-body potassium homeostasis with feedback and feedforward controls

The compartment model of Stadt, Leete, Devinyak and Layton (2022): potassium amounts in the gut,
plasma, interstitial and intracellular fluid and the normalized aldosterone level, with its
intermediate flows, its vector field and the solutions of its equations.

## References

* M. M. Stadt, J. Leete, S. Devinyak and A. T. Layton, "A mathematical model of potassium
  homeostasis: effect of feedforward and feedback controls", PLoS Computational Biology 18(12),
  e1010607 (2022), Materials and methods, Eqs. (1)–(24), (27)–(31), and Table 1.
-/

@[expose] public section

namespace Domains.Biology.WholeBodyPotassium

open Filter Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

/-- **Piecewise continuous input.** For every `T > 0` there is a finite set of breaks such that
`f` is continuous on `[0, T]` minus the breaks, has a finite right limit at every `t ∈ [0, T)`
and a finite left limit at every `t ∈ (0, T]`. Values at the breaks may differ from the
limits. -/
def PiecewiseContinuousInput (f : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ breaks : Finset ℝ,
    ContinuousOn f (Set.Icc 0 T \ (↑breaks : Set ℝ)) ∧
    (∀ t ∈ Set.Ico 0 T, ∃ r : ℝ, Tendsto f (𝓝[Set.Ioi t] t) (𝓝 r)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∃ l : ℝ, Tendsto f (𝓝[Set.Iio t] t) (𝓝 l))

/-- **Parameters of the potassium model.** Real constants with `vPl`, `vInt`, `vIC`, `kGut`,
`pECF`, `pTrans`, `vMax`, `kM`, `phiGFR`, `tAl`, `aDt`, `aCdS`, `bDt`, `bCdS` positive and
`phiDtEq`, `phiCdEq`, `phiInSS` nonnegative; `aCd`, `aIn` and `kICBase` are any reals. -/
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

/-- **State of the potassium model.** The potassium amounts `mGut`, `mPl`, `mInt`, `mIC` in the
gut, plasma, interstitial and intracellular fluid, and the normalized aldosterone level `nAl`. -/
structure State where
  mGut : ℝ
  mPl : ℝ
  mInt : ℝ
  mIC : ℝ
  nAl : ℝ

/-- **Muscle–kidney cross-talk variant.** The baseline model, or cross talk acting on distal
secretion, on collecting-duct secretion, or on collecting-duct reabsorption. -/
inductive Variant
  | baseline
  | distalSecretion
  | collectingSecretion
  | collectingReabsorption

/-- **Concentrations, controls and flows of the potassium model.** One real value for each
concentration, control signal and internal or renal flow named by the fields. -/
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

/-- **Internal and renal potassium flows.** At time `t` and state `x`:
`kPl = mPl / vPl`, `kInt = mInt / vInt`, `kIC = mIC / vIC`,
`kECF = (mPl + mInt) / (vPl + vInt)`, `cAl = 85 * nAl`,
`nAls = max 0 ((kECF / 144) / 0.00972 - 2)`, `rhoAl = (66.4 + 0.273 * cAl) / 89.6050`,
`gammaAl = aDt * cAl ^ bDt`, `lambdaAl = aCdS * cAl ^ bCdS` (`Real.rpow`),
`mGutSS = 0.9 * phiInSS / kGut`, `gammaIn = max 1 (aIn * (mGut - mGutSS) + 1)`,
`omega = max 0 (m * (kIC - kICBase) + 1)` with `m = 0` in the baseline, `m = -0.1` for
collecting-duct reabsorption and `m = 0.1` otherwise,
`phiECF = pECF * (kPl - kInt)`, `phiECtoIC = rhoAl * insulin t * mmRate vMax kM kInt`,
`phiICtoEC = pTrans * (kIC - kInt)`, `phiFil = phiGFR * kPl`, `phiProx = 0.92 * phiFil`,
`phiMd = phiFil - phiProx`, `phiDt = phiDtEq * gammaAl * gammaIn` (times `omega` for distal
secretion), `phiDtK = phiMd + phiDt`, `phiCd = phiCdEq * lambdaAl` (times `omega` for
collecting-duct secretion), `phiCdR = aCd * phiDtK` (times `omega` for collecting-duct
reabsorption) and `phiUK = phiDtK + phiCd - phiCdR`. These are defined for every state; for a
negative `cAl` the powers take `Real.rpow`'s values, and `mmRate vMax kM kInt` divides by
`kM + kInt`, which is `0` when that sum is `0`. -/
noncomputable def flowsAt (p : Parameters) (insulin : ℝ → ℝ) (v : Variant) (t : ℝ)
    (x : State) : Flows :=
  let kPl := x.mPl / p.vPl
  let kInt := x.mInt / p.vInt
  let kIC := x.mIC / p.vIC
  let kECF := (x.mPl + x.mInt) / (p.vPl + p.vInt)
  let cAl := 85 * x.nAl
  let nAls := max 0 ((kECF / 144) / 0.00972 - 2)
  let rhoAl := (66.4 + 0.273 * cAl) / 89.6050
  let gammaAl := p.aDt * Real.rpow cAl p.bDt
  let lambdaAl := p.aCdS * Real.rpow cAl p.bCdS
  let mGutSS := 0.9 * p.phiInSS / p.kGut
  let gammaIn := max 1 (p.aIn * (x.mGut - mGutSS) + 1)
  let omega := max 0
    ((match v with
      | .baseline => 0
      | .collectingReabsorption => -0.1
      | _ => 0.1) * (kIC - p.kICBase) + 1)
  let phiFil := p.phiGFR * kPl
  let phiProx := 0.92 * phiFil
  let phiMd := phiFil - phiProx
  let phiDt := p.phiDtEq * gammaAl * gammaIn *
    (match v with | .distalSecretion => omega | _ => 1)
  let phiDtK := phiMd + phiDt
  let phiCd := p.phiCdEq * lambdaAl *
    (match v with | .collectingSecretion => omega | _ => 1)
  let phiCdR := p.aCd * phiDtK *
    (match v with | .collectingReabsorption => omega | _ => 1)
  { kPl := kPl, kInt := kInt, kIC := kIC, kECF := kECF, cAl := cAl, nAls := nAls,
    rhoAl := rhoAl, gammaAl := gammaAl, lambdaAl := lambdaAl, mGutSS := mGutSS,
    gammaIn := gammaIn, omega := omega,
    phiECF := p.pECF * (kPl - kInt),
    phiECtoIC := rhoAl * insulin t * mmRate p.vMax p.kM kInt,
    phiICtoEC := p.pTrans * (kIC - kInt),
    phiFil := phiFil, phiProx := phiProx, phiMd := phiMd, phiDt := phiDt,
    phiDtK := phiDtK, phiCd := phiCd, phiCdR := phiCdR,
    phiUK := phiDtK + phiCd - phiCdR }

/-- **Potassium model vector field.** With `f = flowsAt p insulin v t x`:
`mGut' = 0.9 * intake t - kGut * mGut`, `mPl' = kGut * mGut - f.phiECF - f.phiUK`,
`mInt' = f.phiECF - f.phiECtoIC + f.phiICtoEC`, `mIC' = f.phiECtoIC - f.phiICtoEC` and
`nAl' = (f.nAls - nAl) / tAl`, for every state, with the conventions stated on `flowsAt`. -/
noncomputable def rhs (p : Parameters) (intake insulin : ℝ → ℝ) (v : Variant) (t : ℝ)
    (x : State) : State :=
  let f := flowsAt p insulin v t x
  { mGut := 0.9 * intake t - p.kGut * x.mGut
    mPl := p.kGut * x.mGut - f.phiECF - f.phiUK
    mInt := f.phiECF - f.phiECtoIC + f.phiICtoEC
    mIC := f.phiECtoIC - f.phiICtoEC
    nAl := (f.nAls - x.nAl) / p.tAl }

/-- **Solution of the potassium model.** A trajectory `x` with `mInt / vInt ≥ 0` and
`nAl ≥ 0` at every `t ≥ 0`, each component continuous on `[0, ∞)`, and, at every `t > 0` where
both `intake` and `insulin` are continuous, each component differentiable at `t` with
derivative the corresponding component of `rhs p intake insulin v t (x t)`. -/
def IsSolution (p : Parameters) (intake insulin : ℝ → ℝ) (v : Variant) (x : ℝ → State) :
    Prop :=
  (∀ t ∈ Set.Ici 0, 0 ≤ (x t).mInt / p.vInt ∧ 0 ≤ (x t).nAl) ∧
  ContinuousOn (fun t => (x t).mGut) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mPl) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mInt) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).mIC) (Set.Ici 0) ∧
  ContinuousOn (fun t => (x t).nAl) (Set.Ici 0) ∧
  ∀ t : ℝ, 0 < t → ContinuousAt intake t → ContinuousAt insulin t →
    HasDerivAt (fun s => (x s).mGut) (rhs p intake insulin v t (x t)).mGut t ∧
    HasDerivAt (fun s => (x s).mPl) (rhs p intake insulin v t (x t)).mPl t ∧
    HasDerivAt (fun s => (x s).mInt) (rhs p intake insulin v t (x t)).mInt t ∧
    HasDerivAt (fun s => (x s).mIC) (rhs p intake insulin v t (x t)).mIC t ∧
    HasDerivAt (fun s => (x s).nAl) (rhs p intake insulin v t (x t)).nAl t

end Domains.Biology.WholeBodyPotassium
