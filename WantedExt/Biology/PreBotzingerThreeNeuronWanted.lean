/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three-neuron reduced model of mixed-mode oscillations in the pre-Bötzinger complex

Three mutually excitatory, non-spiking activity-based neurons, `i ∈ {1, 2, 3}`
(`Fin 3` below), each standing for a cluster of pre-Bötzinger neurons of similar
excitability, with membrane potentials `Vᵢ` and persistent-sodium inactivation
variables `h_NaPi` satisfying

`C dVᵢ/dt = -I_NaPi - I_Li - I_SynEi`,
`τ_hNaP(Vᵢ) dh_NaPi/dt = h_NaP∞(Vᵢ) - h_NaPi`,

with capacitance `C > 0` and currents

`I_NaPi = ḡ_NaP m_NaP∞(Vᵢ) h_NaPi (Vᵢ - E_Na)`,
`I_Li = ḡ_L (Vᵢ - E_Li)`,
`I_SynEi = ∑_{j ≠ i} w_ji f(Vⱼ) ḡ_SynE (Vᵢ - E_SynE)`,

where the leak reversal potentials `E_Li` differ between the neurons and set their
excitabilities, the connection weights are equal, `w_ji = w ≥ 0`, and `f` is the
piecewise-linear synaptic output on `[Vmin, Vmax]`, `m_NaP∞` and `h_NaP∞` are Boltzmann
functions and `τ_hNaP(V) = τ_hNaPmax / cosh ((V - V_τhNaP) / k_τhNaP)`. The page
restrictions `Vmin < Vmax`, positive conductances, `τ_hNaPmax > 0` and nonzero slopes
`k_mNaP`, `k_hNaP`, `k_τhNaP` make the displayed formulas defined. Persistent-sodium
activation is instantaneous (it enters only through `m_NaP∞`, with no state variable);
fast spiking currents are omitted. The locking ratios and bifurcation diagrams reported
for the reduced network are numerical results and are not stated here.

Sources: B. J. Bacak, T. Kim, J. C. Smith, J. E. Rubin and I. A. Rybak,
"Mixed-mode oscillations and population bursting in the pre-Bötzinger complex",
eLife 5 (2016), e13403, https://doi.org/10.7554/elife.13403, Materials and methods,
"Reduced model formalization", Equations (10)–(18) and Table 2.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

namespace WantedExt.Biology.PreBotzingerThreeNeuronWanted

open scoped BigOperators

/-- Network state: the membrane potentials `Vᵢ` and the persistent-sodium inactivation variables
`h_NaPi`, each indexed by the three neurons `i ∈ {1, 2, 3}`. -/
abbrev State := (Fin 3 → ℝ) × (Fin 3 → ℝ)

/-- Biophysical parameters of the three-neuron reduced model: capacitance, maximal conductances,
reversal potentials (one leak reversal `E_Li` for each neuron), the common synaptic weight, the
output thresholds and the Boltzmann and time-constant parameters. -/
structure Params where
  /-- Membrane capacitance `C`. -/
  C : ℝ
  /-- Maximal persistent-sodium conductance `ḡ_NaP`. -/
  gNaP : ℝ
  /-- Leak conductance `ḡ_L`. -/
  gL : ℝ
  /-- Maximal excitatory synaptic conductance `ḡ_SynE`. -/
  gSynE : ℝ
  /-- Sodium reversal potential `E_Na`. -/
  ENa : ℝ
  /-- Leak reversal potentials `E_Li`, one per neuron, setting their excitabilities. -/
  EL : Fin 3 → ℝ
  /-- Excitatory synaptic reversal potential `E_SynE`. -/
  ESynE : ℝ
  /-- Common connection weight `w`, with `w_ji = w` for all `j ≠ i`. -/
  w : ℝ
  /-- Lower knee `Vmin` of the synaptic output function. -/
  Vmin : ℝ
  /-- Upper knee `Vmax` of the synaptic output function. -/
  Vmax : ℝ
  /-- Half-activation voltage `V_mNaP` of persistent-sodium activation. -/
  VmNaP : ℝ
  /-- Slope factor `k_mNaP` of persistent-sodium activation. -/
  kmNaP : ℝ
  /-- Half-inactivation voltage `V_hNaP` of persistent-sodium inactivation. -/
  VhNaP : ℝ
  /-- Slope factor `k_hNaP` of persistent-sodium inactivation. -/
  khNaP : ℝ
  /-- Midpoint voltage `V_τhNaP` of the inactivation time constant. -/
  Vtau : ℝ
  /-- Slope factor `k_τhNaP` of the inactivation time constant. -/
  ktau : ℝ
  /-- Maximal inactivation time constant `τ_hNaPmax`. -/
  tauMax : ℝ

/-- The model's restrictions: positive capacitance and conductances, nonnegative weight, output
thresholds with `V_min < V_max`, positive maximal time constant, nonzero slope parameters (needed
for the displayed Boltzmann and time-constant formulas to be defined) and pairwise distinct leak
reversals. -/
structure Params.Valid (p : Params) : Prop where
  /-- The capacitance is positive. -/
  C_pos : 0 < p.C
  /-- The persistent-sodium conductance is positive. -/
  gNaP_pos : 0 < p.gNaP
  /-- The leak conductance is positive. -/
  gL_pos : 0 < p.gL
  /-- The synaptic conductance is positive. -/
  gSynE_pos : 0 < p.gSynE
  /-- The common weight is nonnegative. -/
  w_nonneg : 0 ≤ p.w
  /-- The output thresholds are ordered. -/
  Vlt : p.Vmin < p.Vmax
  /-- The maximal time constant is positive. -/
  tauMax_pos : 0 < p.tauMax
  /-- The activation slope is nonzero. -/
  km_ne : p.kmNaP ≠ 0
  /-- The inactivation slope is nonzero. -/
  kh_ne : p.khNaP ≠ 0
  /-- The time-constant slope is nonzero. -/
  ktau_ne : p.ktau ≠ 0
  /-- The leak reversal potentials differ between the neurons. -/
  EL_injective : Function.Injective p.EL

namespace Params

/-- Synaptic output function `f`: `0` below `Vmin`, `(V - Vmin) / (Vmax - Vmin)` on
`[Vmin, Vmax)` and `1` above. -/
noncomputable def synOut (p : Params) (V : ℝ) : ℝ :=
  if V < p.Vmin then 0 else if V < p.Vmax then (V - p.Vmin) / (p.Vmax - p.Vmin) else 1

/-- Steady-state persistent-sodium activation
`m_NaP∞(V) = (1 + e ^ ((V - V_mNaP) / k_mNaP))⁻¹`. -/
noncomputable def mNaPInf (p : Params) (V : ℝ) : ℝ :=
  (1 + Real.exp ((V - p.VmNaP) / p.kmNaP))⁻¹

/-- Steady-state persistent-sodium inactivation
`h_NaP∞(V) = (1 + e ^ ((V - V_hNaP) / k_hNaP))⁻¹`. -/
noncomputable def hNaPInf (p : Params) (V : ℝ) : ℝ :=
  (1 + Real.exp ((V - p.VhNaP) / p.khNaP))⁻¹

/-- Inactivation time constant `τ_hNaP(V) = τ_hNaPmax / cosh ((V - V_τhNaP) / k_τhNaP)`, the
function Bacak et al. (2016) write `τ_hNaP` in (16) and `τ_hNaP∞` in (18). -/
noncomputable def tauHNaP (p : Params) (V : ℝ) : ℝ :=
  p.tauMax / Real.cosh ((V - p.Vtau) / p.ktau)

/-- Persistent-sodium current `I_NaPi = ḡ_NaP m_NaP∞(Vᵢ) h_NaPi (Vᵢ - E_Na)`. -/
noncomputable def iNaP (p : Params) (x : State) (i : Fin 3) : ℝ :=
  p.gNaP * p.mNaPInf (x.1 i) * x.2 i * (x.1 i - p.ENa)

/-- Leak current `I_Li = ḡ_L (Vᵢ - E_Li)`. -/
def iL (p : Params) (x : State) (i : Fin 3) : ℝ :=
  p.gL * (x.1 i - p.EL i)

/-- Excitatory synaptic current `I_SynEi = ∑_{j ≠ i} w f(Vⱼ) ḡ_SynE (Vᵢ - E_SynE)` with
equal weights `w_ji = w`. -/
noncomputable def iSynE (p : Params) (x : State) (i : Fin 3) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    p.w * p.synOut (x.1 j) * p.gSynE * (x.1 i - p.ESynE)

/-- Governing data of the reduced model: a vector field on `State` whose components satisfy the
model's voltage and inactivation equations, `C dVᵢ/dt = -I_NaPi - I_Li - I_SynEi` and
`τ_hNaP(Vᵢ) dh_NaPi/dt = h_NaP∞(Vᵢ) - h_NaPi`. -/
structure ReducedModel (p : Params) where
  /-- The governing vector field. -/
  field : State → State
  /-- The voltage equations `C dVᵢ/dt = -I_NaPi - I_Li - I_SynEi`. -/
  voltage_eq : ∀ x i, p.C * (field x).1 i = -p.iNaP x i - p.iL x i - p.iSynE x i
  /-- The inactivation equations `τ_hNaP(Vᵢ) dh_NaPi/dt = h_NaP∞(Vᵢ) - h_NaPi`. -/
  gate_eq : ∀ x i, p.tauHNaP (x.1 i) * (field x).2 i = p.hNaPInf (x.1 i) - x.2 i

/-- **Three-neuron reduced model of mixed-mode oscillations in the pre-Bötzinger
complex.** For parameters satisfying the page restrictions, the governing data of
the reduced network of three mutually excitatory, non-spiking activity-based neurons
with persistent-sodium, leak and excitatory synaptic currents, equal weights
`w_ji = w`, the piecewise-linear output and the Boltzmann gating functions above.

Sources: B. J. Bacak, T. Kim, J. C. Smith, J. E. Rubin and I. A. Rybak,
"Mixed-mode oscillations and population bursting in the pre-Bötzinger complex",
eLife 5 (2016), e13403, https://doi.org/10.7554/elife.13403, Materials and methods,
"Reduced model formalization", Equations (10)–(18) and Table 2. -/
public def_wanted threeNeuronModel (p : Params) (hp : p.Valid) : ReducedModel p

end Params

end WantedExt.Biology.PreBotzingerThreeNeuronWanted
