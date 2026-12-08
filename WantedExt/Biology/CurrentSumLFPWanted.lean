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
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Current-sum local field potential of an integrate-and-fire network -/

@[expose] public section

namespace WantedExt.Biology.CurrentSumLFPWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

abbrev Neuron := Fin 5000

def isPyramidal (E : Finset Neuron) (k : Neuron) : Bool := decide (k ∈ E)

def membraneTime (E : Finset Neuron) (k : Neuron) : ℝ := if k ∈ E then 20 else 10

def refractoryTime (E : Finset Neuron) (k : Neuron) : ℝ := if k ∈ E then 2 else 1

/-- Synaptic parameters of the network. For each synapse type `c` (`true` = AMPA,
`false` = GABA) and receiving population `q` (`true` = pyramidal, `false` = interneurons),
a rise time `rise c q` and a decay time `decay c q` with `0 < rise c q < decay c q`;
for each presynaptic population `j` and postsynaptic population `q`, a nonnegative
recurrent efficacy `efficacy j q` (pyramidal cells make AMPA synapses, interneurons GABA
synapses); and for each postsynaptic population `q`, a nonnegative efficacy
`externalEfficacy q` of the external AMPA input.

Source: A. Mazzoni, S. Panzeri, N. K. Logothetis, N. Brunel, PLoS Computational Biology
4(12) (2008), e1000239, Methods, Equations 2–5 and Tables 2–3; no numerical values are
fixed here. -/
structure SynapticParameters where
  rise : Bool → Bool → ℝ
  decay : Bool → Bool → ℝ
  risePositive : ∀ c q, 0 < rise c q
  riseLessDecay : ∀ c q, rise c q < decay c q
  efficacy : Bool → Bool → ℝ≥0
  externalEfficacy : Bool → ℝ≥0

noncomputable def synapticPulse (J : ℝ≥0) (τm τr τd t spike : ℝ) : ℝ :=
  if spike + 1 ≤ t then
    (J : ℝ) * τm / (τd - τr) *
      (Real.exp (-(t - spike - 1) / τd) - Real.exp (-(t - spike - 1) / τr))
  else 0

noncomputable def trainCurrent (J : ℝ≥0) (τm τr τd : ℝ) (S : Set ℝ) (t : ℝ) : ℝ :=
  ∑' s : S, synapticPulse J τm τr τd t s

def LocallyFiniteSpikes (S : Set ℝ) : Prop :=
  ∀ a b : ℝ, (S ∩ Set.Icc a b).Finite

structure NetworkTrace where
  connected : Neuron × Neuron → Bool
  spikeTimes : Neuron → Set ℝ
  externalSpikeTimes : Neuron → Set ℝ
  voltage : Neuron → ℝ → ℝ
  ampa : Neuron → ℝ → ℝ
  gaba : Neuron → ℝ → ℝ

/-- Random connectivity under a measure `P`. Every directed pair `(j, k)` with `j ≠ k`
belongs to the eligible set `pairs` (whether self-pairs `(k, k)` belong to it is left to
the caller); for each eligible pair the connection indicator `(R ω).connected (j, k)`
is measurable and true with `P`-probability `1/5`; these indicators are mutually
independent under `P`; and every pair outside `pairs` is unconnected `P`-almost surely.

Source: Mazzoni et al. (2008), Methods, Model: "the connection probability between any
directed pair of cells is 0.2". The source does not state the independence of different
pairs. -/
def ConnectionLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (pairs : Finset (Neuron × Neuron)) (R : Ω → NetworkTrace) : Prop :=
  (∀ j k : Neuron, j ≠ k → (j, k) ∈ pairs) ∧
  (∀ e ∈ pairs, Measurable (fun ω => (R ω).connected e) ∧
    P.real {ω | (R ω).connected e = true} = (1 : ℝ) / 5) ∧
  iIndepFun (fun e : {e // e ∈ pairs} => fun ω => (R ω).connected e) P ∧
  (∀ e, e ∉ pairs → ∀ᵐ ω ∂P, (R ω).connected e = false)

/-- Each external train has Poisson counts with integrated common rate and independent
increments on disjoint bounded intervals. No independence between receiving cells is imposed. -/
def CommonRatePoissonDrive {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (rate : ℝ → ℝ≥0) (R : Ω → NetworkTrace) : Prop :=
  Measurable rate ∧
  (∀ a b : ℝ, IntegrableOn (fun u => (rate u : ℝ)) (Set.Icc a b)) ∧
  (∀ k, ∀ᵐ ω ∂P, LocallyFiniteSpikes ((R ω).externalSpikeTimes k)) ∧
  (∀ k a b, a ≤ b →
    HasLaw (fun ω => (((R ω).externalSpikeTimes k) ∩ Set.Ioc a b).ncard)
      (poissonMeasure (Real.toNNReal (∫ u in Set.Ioc a b, (rate u : ℝ)))) P) ∧
  (∀ k (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i ≤ b i) →
    Pairwise (fun i j => Disjoint (Set.Ioc (a i) (b i)) (Set.Ioc (a j) (b j))) →
    iIndepFun (fun i ω =>
      (((R ω).externalSpikeTimes k) ∩ Set.Ioc (a i) (b i)).ncard) P)

def activeTimes (E : Finset Neuron) (R : NetworkTrace) (k : Neuron) : Set ℝ :=
  {t | ∀ s ∈ R.spikeTimes k, t < s ∨ s + refractoryTime E k < t}

/-- Admissible sample path `R` of the network with pyramidal set `E` and synaptic
parameters `p`. Every spike train is locally finite. The AMPA current of neuron `k`
at time `t` is the sum, over the spikes `s` of the pyramidal cells `j` with `(j, k)`
connected and over the external spikes `s` of `k`, of the pulses
`J τ_m(k) / (τ_d − τ_r) · (exp(−(t − s − 1)/τ_d) − exp(−(t − s − 1)/τ_r))`
for `t ≥ s + 1` (and `0` before), where `J` is the efficacy of the presynaptic
population, or the external efficacy, on the population of `k`, and `τ_r`, `τ_d` are
the AMPA rise and decay times on that population. Its GABA current is the same sum
over the connected interneurons, with the GABA times. These pulse sums converge and
both currents are nonnegative. `V_k(t) = 18` exactly at the spike times of `k` and
`V_k(t) < 18` otherwise; `V_k` is continuous away from spikes and left-continuous at
each spike `s`, and `V_k = 11` on `(s, s + τ_rp(k)]`. Outside the intervals
`[s, s + τ_rp(k)]`, `τ_m(k) V_k' = −V_k + I_{A,k} − I_{G,k}`, with the derivative
taken within that set. Here `τ_m = 20`, `τ_rp = 2` for pyramidal cells and
`τ_m = 10`, `τ_rp = 1` for interneurons (ms, mV).

Source: Mazzoni et al. (2008), Methods, Equations 1–5 and Table 3. -/
structure AdmissibleTrace (E : Finset Neuron) (p : SynapticParameters)
    (R : NetworkTrace) : Prop where
  spikesLocallyFinite : ∀ k, LocallyFiniteSpikes (R.spikeTimes k)
  externalSpikesLocallyFinite : ∀ k, LocallyFiniteSpikes (R.externalSpikeTimes k)
  currentsNonnegative : ∀ k t, 0 ≤ R.ampa k t ∧ 0 ≤ R.gaba k t
  recurrentSummable : ∀ j k t, R.connected (j, k) = true →
    Summable (fun s : R.spikeTimes j =>
      synapticPulse (p.efficacy (isPyramidal E j) (isPyramidal E k))
        (membraneTime E k) (p.rise (isPyramidal E j) (isPyramidal E k))
        (p.decay (isPyramidal E j) (isPyramidal E k)) t s)
  externalSummable : ∀ k t,
    Summable (fun s : R.externalSpikeTimes k =>
      synapticPulse (p.externalEfficacy (isPyramidal E k))
        (membraneTime E k) (p.rise true (isPyramidal E k))
        (p.decay true (isPyramidal E k)) t s)
  ampaEq : ∀ k t, R.ampa k t =
    (∑ j ∈ E, if R.connected (j, k) = true then
      trainCurrent (p.efficacy true (isPyramidal E k))
        (membraneTime E k) (p.rise true (isPyramidal E k))
        (p.decay true (isPyramidal E k)) (R.spikeTimes j) t else 0) +
    trainCurrent (p.externalEfficacy (isPyramidal E k))
      (membraneTime E k) (p.rise true (isPyramidal E k))
      (p.decay true (isPyramidal E k)) (R.externalSpikeTimes k) t
  gabaEq : ∀ k t, R.gaba k t =
    ∑ j ∈ Eᶜ, if R.connected (j, k) = true then
      trainCurrent (p.efficacy false (isPyramidal E k))
        (membraneTime E k) (p.rise false (isPyramidal E k))
        (p.decay false (isPyramidal E k)) (R.spikeTimes j) t else 0
  threshold : ∀ k t, R.voltage k t = 18 ↔ t ∈ R.spikeTimes k
  belowThreshold : ∀ k t, t ∉ R.spikeTimes k → R.voltage k t < 18
  continuousOffSpikes : ∀ k t, t ∉ R.spikeTimes k → ContinuousAt (R.voltage k) t
  thresholdLeftLimit : ∀ k s, s ∈ R.spikeTimes k →
    ContinuousWithinAt (R.voltage k) (Set.Iic s) s
  resetRefractory : ∀ k s, s ∈ R.spikeTimes k →
    ∀ t ∈ Set.Ioc s (s + refractoryTime E k), R.voltage k t = 11
  membraneEquation : ∀ k t, t ∈ activeTimes E R k →
    ∃ d : ℝ, HasDerivWithinAt (R.voltage k) d (activeTimes E R k) t ∧
      membraneTime E k * d = -R.voltage k t + R.ampa k t - R.gaba k t

/-- The simulated local field potential is the unnormalised sum of absolute AMPA and
GABA synaptic currents onto the 4,000 pyramidal receiving cells of a 5,000-cell network.
Interneurons are excluded as receivers in this observable, but their outgoing GABA
currents enter `AdmissibleTrace.gabaEq`. The separate nonnegative current magnitudes
enter the membrane equation with opposite signs and the LFP with the same sign.

The network hypotheses record independent directed connections of probability 0.2,
20/10 ms membrane constants, resting potential zero, threshold 18 mV, reset 11 mV,
2/1 ms refractory durations, delayed double-exponential AMPA/GABA pulses with 1 ms
latency and rise and decay times depending on the synapse type and the receiving
population, population-dependent efficacy, and external AMPA Poisson trains sharing a
time-varying rate. Rise times are positive and less than their decay times; the rate is
measurable and locally integrable. Locally finite spike sets and summable pulse histories
specify the finite currents used by the simulation, including finite recorded histories.
All distinct directed pairs are eligible; diagonal eligibility is left to the caller.
The membrane equation holds outside spike and refractory intervals, using a derivative
within that active set. External increments are independent on disjoint intervals for
each receiving neuron; no independence between different neurons' external trains is
assumed. No numerical efficacies or rise/decay constants are supplied.

This is a definition of an observable of supplied network traces, not a claim of
existence or uniqueness of network solutions. The approximately open-field pyramidal
dipole, with apical excitation and basal inhibition, motivates the proxy; no quantitative
electromagnetic equivalence is asserted.

Source: A. Mazzoni, S. Panzeri, N. K. Logothetis, N. Brunel, "Encoding of naturalistic
stimuli by local field potential spectra in networks of excitatory and inhibitory
neurons", PLoS Computational Biology 4(12) (2008), e1000239, Methods, Equations 1–5,
Tables 2–3 and "Generation of Simulated Local Field Potentials",
https://doi.org/10.1371/journal.pcbi.1000239. -/
public def_wanted current_sum_lfp_proxy
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : Finset Neuron) (hPopulation : E.card = 4000 ∧ Eᶜ.card = 1000)
    (pairs : Finset (Neuron × Neuron)) (p : SynapticParameters)
    (rate : ℝ → ℝ≥0) (R : Ω → NetworkTrace)
    (hConnections : ConnectionLaw P pairs R)
    (hExternal : CommonRatePoissonDrive P rate R)
    (hNetwork : ∀ᵐ ω ∂P, AdmissibleTrace E p (R ω)) :
    {LFP : Ω → ℝ → ℝ // ∀ ω t,
      LFP ω t = ∑ k ∈ E, (|((R ω).ampa k t)| + |((R ω).gaba k t)|)}

end WantedExt.Biology.CurrentSumLFPWanted
