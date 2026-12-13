/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace WantedExt.Biology.FourPopulationRespiratoryModelWanted

open scoped BigOperators

structure Params where
  C : ℝ
  gNaP : ℝ
  gK : ℝ
  gAD : ℝ
  gL : ℝ
  gSynE : ℝ
  gSynI : ℝ
  ENa : ℝ
  EK : ℝ
  EL : ℝ
  ESynE : ℝ
  ESynI : ℝ
  Vhalf : ℝ
  kV : Fin 4 → ℝ
  tauMax : ℝ
  tauAD : Fin 3 → ℝ
  kAD : Fin 3 → ℝ
  a12 : ℝ
  b : Fin 3 → Fin 4 → ℝ
  c : Fin 3 → Fin 4 → ℝ
  d : Fin 3 → ℝ

structure Params.Valid (p : Params) : Prop where
  C_pos : 0 < p.C
  gNaP_pos : 0 < p.gNaP
  gK_pos : 0 < p.gK
  gAD_pos : 0 < p.gAD
  gL_pos : 0 < p.gL
  gSynE_pos : 0 < p.gSynE
  gSynI_pos : 0 < p.gSynI
  kV_pos : ∀ i, 0 < p.kV i
  tauMax_pos : 0 < p.tauMax
  tauAD_pos : ∀ k, 0 < p.tauAD k
  kAD_pos : ∀ k, 0 < p.kAD k
  a12_nonneg : 0 ≤ p.a12
  b_nonneg : ∀ j i, 0 ≤ p.b j i
  c_nonneg : ∀ k i, 0 ≤ p.c k i
  d_nonneg : ∀ k, 0 ≤ p.d k

structure State where
  V : Fin 4 → ℝ
  hNaP : ℝ
  mAD : Fin 3 → ℝ

namespace Params

noncomputable def popOut (p : Params) (i : Fin 4) (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V - p.Vhalf) / p.kV i))

noncomputable def mNaP (_p : Params) (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V + 40) / 6))

noncomputable def hNaPInf (_p : Params) (V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V + 48) / 6))

noncomputable def tauHNaP (p : Params) (V : ℝ) : ℝ :=
  p.tauMax / Real.cosh ((V + 48) / 12)

noncomputable def mK (_p : Params) (V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V + 29) / 4))

noncomputable def iNaP (p : Params) (x : State) : ℝ :=
  p.gNaP * p.mNaP (x.V 0) * x.hNaP * (x.V 0 - p.ENa)

noncomputable def iK (p : Params) (x : State) : ℝ :=
  p.gK * (p.mK (x.V 0)) ^ 4 * (x.V 0 - p.EK)

noncomputable def iAD (p : Params) (x : State) (k : Fin 3) : ℝ :=
  p.gAD * x.mAD k * (x.V k.succ - p.EK)

noncomputable def iL (p : Params) (x : State) (i : Fin 4) : ℝ :=
  p.gL * (x.V i - p.EL)

noncomputable def iSynE (p : Params) (x : State) (i : Fin 4) : ℝ :=
  p.gSynE * (x.V i - p.ESynE) *
    ((if i = 1 then p.a12 * p.popOut 0 (x.V 0) else 0) +
      ∑ k, p.c k i * p.d k)

noncomputable def iSynI (p : Params) (x : State) (i : Fin 4) : ℝ :=
  p.gSynI * (x.V i - p.ESynI) *
    ∑ k : Fin 3, if k.succ = i then 0 else p.b k i * p.popOut k.succ (x.V k.succ)

structure ReducedModel (p : Params) where
  field : State → State
  voltage1 : ∀ x, p.C * (field x).V 0 =
    -p.iNaP x - p.iK x - p.iL x 0 - p.iSynE x 0 - p.iSynI x 0
  voltageAD : ∀ x k, p.C * (field x).V k.succ =
    -p.iAD x k - p.iL x k.succ - p.iSynE x k.succ - p.iSynI x k.succ
  gate : ∀ x, p.tauHNaP (x.V 0) * (field x).hNaP =
    p.hNaPInf (x.V 0) - x.hNaP
  adapt : ∀ x k, p.tauAD k * (field x).mAD k =
    p.kAD k * p.popOut k.succ (x.V k.succ) - x.mAD k

/-- **Four-population reduced model of the respiratory central pattern generator.**
For parameters `p : Params` satisfying `p.Valid` (positive capacitance `C`,
conductances `gNaP`, `gK`, `gAD`, `gL`, `gSynE`, `gSynI`, output slopes `kV i`,
maximal inactivation time constant `tauMax`, adaptation time constants `tauAD k`
and gains `kAD k`; nonnegative excitatory weight `a12`, inhibitory weights
`b j i`, drive weights `c k i` and drives `d k`), the governing data of the
four-population network: population 1 is the excitatory pre-inspiratory
population of the pre-Bötzinger complex, population 2 the inhibitory
early-inspiratory population of the pre-Bötzinger complex, and populations 3
and 4 the inhibitory post-inspiratory and augmenting-expiratory populations of
the Bötzinger complex. Index `0 : Fin 4` is population 1 and `k.succ : Fin 4`
for `k : Fin 3` is population `k + 2`. The returned `field : State → State`
supplies the instantaneous rates, so `(field x).V`, `(field x).hNaP` and
`(field x).mAD` are the time derivatives of the voltages, the inactivation
variable and the adaptation variables at `x`. Inhibition runs from populations
2–4 to every population (including population 1), with self-exclusion `j ≠ i`;
population 2 receives additional excitation from population 1 and drives enter
through nonnegative weights `c` and `d`. The defining conditions are the voltage
equations `p.C * (field x).V 0 = -p.iNaP x - p.iK x - p.iL x 0 - p.iSynE x 0
- p.iSynI x 0` and `p.C * (field x).V k.succ = -p.iAD x k - p.iL x k.succ
- p.iSynE x k.succ - p.iSynI x k.succ`, the slow equations
`p.tauHNaP (x.V 0) * (field x).hNaP = p.hNaPInf (x.V 0) - x.hNaP` and
`p.tauAD k * (field x).mAD k = p.kAD k * p.popOut k.succ (x.V k.succ) - x.mAD k`,
with currents `p.iNaP x = p.gNaP * p.mNaP (x.V 0) * x.hNaP * (x.V 0 - p.ENa)`,
`p.iK x = p.gK * (p.mK (x.V 0)) ^ 4 * (x.V 0 - p.EK)`,
`p.iAD x k = p.gAD * x.mAD k * (x.V k.succ - p.EK)`,
`p.iL x i = p.gL * (x.V i - p.EL)`,
`p.iSynE x i = p.gSynE * (x.V i - p.ESynE) * ((if i = 1 then p.a12 * p.popOut 0
(x.V 0) else 0) + ∑ k, p.c k i * p.d k)`,
`p.iSynI x i = p.gSynI * (x.V i - p.ESynI) * ∑ k : Fin 3, if k.succ = i then 0
else p.b k i * p.popOut k.succ (x.V k.succ)`,
sigmoid `p.popOut i V = 1 / (1 + Real.exp (-(V - p.Vhalf) / p.kV i))`, and gating
functions `p.mNaP V = 1 / (1 + Real.exp (-(V + 40) / 6))`,
`p.hNaPInf V = 1 / (1 + Real.exp ((V + 48) / 6))`,
`p.tauHNaP V = p.tauMax / Real.cosh ((V + 48) / 12)` and
`p.mK V = 1 / (1 + Real.exp (-(V + 29) / 4))`.

Sources: J. E. Rubin, N. A. Shevtsova, G. B. Ermentrout, J. C. Smith and I. A. Rybak,
"Multiple Rhythmic States in a Model of the Respiratory Central Pattern Generator",
Journal of Neurophysiology 101(4) (2009), 2146–2165, https://doi.org/10.1152/jn.90958.2008;
published version (PubMed Central https://pmc.ncbi.nlm.nih.gov/articles/PMC2695631/),
Methods, "Model description", Equations (1)–(6) (voltage equations, currents including the
excitatory input from neuron 1 to neuron 2, inhibitory synaptic currents, sigmoidal outputs,
slow inactivation and adaptation, gating functions), and "Model parameters" (default values;
drives and transections). -/
public def_wanted fourPopulationRespiratoryModel (p : Params) (hp : p.Valid) :
    ReducedModel p

end Params

end WantedExt.Biology.FourPopulationRespiratoryModelWanted
