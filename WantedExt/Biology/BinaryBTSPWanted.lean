/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.BinaryBTSP

@[expose] public section

namespace WantedExt.Biology.BinaryBTSPWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Neuroscience.BinaryBTSP
open scoped unitInterval

/-- The update rate `f_q / 2`: the probability that a plateau of rate `f_q`, followed by an
independent fair update coin, makes the whole neuron update. -/
noncomputable def updateRate (f_q : unitInterval) : unitInterval :=
  ⟨(f_q : ℝ) / 2, by constructor <;> linarith [f_q.2.1, f_q.2.2]⟩

/-- Independent-synapse estimate for a fixed cue gate. For `M ≥ 1` stored items, a cue with `d`
active coordinates and cue gate `b`: the product law on `{0,1}^d` of independent Bernoulli bits of
rate `f_w * θ_b`, where `θ_true = (1 + (1 - f_p f_q)^(M-1))/2` and
`θ_false = (1 - (1 - f_p f_q)^(M-1))/2`. For a present connection these are the exact marginal
probabilities of the shared-gate model's final synapses
(`Domains.Biology.Neuroscience.BinaryBTSP.present_fixed_cue`), and the independent mask gives the
factor `f_w`. -/
noncomputable def independentSynapses (M d : ℕ) (f_p f_q f_w : unitInterval) (b : Bool) :
    Measure (Fin d → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false
    (f_w * theta b (f_p * updateRate f_q) (M - 1))

/-- The McCulloch–Pitts input count for a binary cue and binary final synapses. -/
noncomputable def inputCount {m : ℕ} (x weights : Fin m → Bool) : ℕ :=
  {i | x i = true ∧ weights i = true}.ncard

/-- The memory trace is the neurons whose input count strictly exceeds the threshold. -/
noncomputable def memoryTrace {m n : ℕ} (weights : Fin n → Fin m → Bool)
    (x : Fin m → Bool) (v_th : ℝ) : Set (Fin n) :=
  {j | v_th < (inputCount x (weights j) : ℝ)}

/-- Independent-synapse firing estimate for a cue with `d` active coordinates: the probability,
under the independent-synapse law with cue gate `b`, that strictly more than `v_th` of the `d`
synapses are on. -/
noncomputable def firingEstimate (M d : ℕ) (f_p f_q f_w : unitInterval)
    (b : Bool) (v_th : ℝ) : ℝ :=
  (independentSynapses M d f_p f_q f_w b).real
    {weights | v_th < (inputCount (fun _ => true) weights : ℝ)}

/-- The product of an i.i.d. Bernoulli(`f_p`) cue on `m` coordinates, an independent
Bernoulli(`f_q / 2`) gate, and independent synapse vectors with the independent-synapse laws for
gate values true and false. `binary_btsp_probabilities` uses it to state the independence estimate
of the firing probability. -/
noncomputable def independentReplayLaw (M m : ℕ) (f_p f_q f_w : unitInterval) :
    Measure ((Fin m → Bool) × Bool × (Fin m → Bool) × (Fin m → Bool)) :=
  (Measure.pi fun _ : Fin m => bernoulliMeasure true false f_p).prod
    ((bernoulliMeasure true false (updateRate f_q)).prod
      ((independentSynapses M m f_p f_q f_w true).prod
        (independentSynapses M m f_p f_q f_w false)))

/-- Binary stochastic BTSP with zero initial weights, independent connection masks of rate
`f_w`, iid input bits of rate `f_p`, and independent neuron-level effective gates of rate
`f_q / 2` per presentation. An active input toggles a present synapse whenever the whole neuron
updates, without any postsynaptic-firing argument. Repeated item presentations count separately.
The representative-neuron laws apply to each of any finite number of memory neurons.

For a distinguished stored item, `hM` supplies `M ≥ 1`; `Fin d` indexes its active coordinates.
The parity identities and activation marginals are exact for the shared-gate model. Conditional
activation is asserted only when the cue-gate/present-connection event has positive mass.
The firing and random-cue formulas concern `independentSynapses` and `independentReplayLaw`:
these are estimates obtained by treating synapses as independent, rather than unconditional
firing laws of `sampleLaw`. Real thresholds, empty cues and endpoint rates are included.
The binomial lower event is the CDF at `v_th`, so its complement uses strict firing.

Under `0 < f_p * f_q < 1` the activation probabilities straddle one half, their gap has
geometric ratio `1 - f_p * f_q` and tends to zero, and the independent-synapse firing estimate
is weakly larger for the updated neurons. A strict firing gap is not asserted at degenerate
connectivity or thresholds. Adding an independent fair toggle instead makes parity uniform.

Source: Y. Wu and W. Maass, “A simple model for Behavioral Time Scale Synaptic Plasticity (BTSP)
provides content addressable memory with binary synapses and one-shot learning”, Nature
Communications 16 (2025), 342, Results Eq. (1), Methods Lemma 1 and Eqs. (2–3), (8–21),
https://doi.org/10.1038/s41467-024-55563-6. The page re-derives the estimates for the core rule:
the mixture weights here are `f_q / 2` and `1 - f_q / 2`, whereas the source's Eqs. (16), (17)
and (20) use `f_q` and `1 - f_q` in its different update model. -/
theorem_wanted binary_btsp_probabilities (M : ℕ) (hM : 1 ≤ M)
    (f_p f_q f_w : unitInterval) :
    let q := updateRate f_q
    let p_e := theta true (f_p * q) (M - 1)
    let p_o := theta false (f_p * q) (M - 1)
    ((bernoulliMeasure true false f_q).prod (bernoulliMeasure true false (updateRate 1))).real
      {z | z.1 && z.2 = true} = (f_q : ℝ) / 2 ∧
    (∀ (initial input gate : Bool),
      learn initial [gate && input] = if gate && input then !initial else initial) ∧
    (∀ toggles : List Bool,
      learn false toggles = (toggles.count true % 2 == 1)) ∧
    (∀ (N : ℕ) (p : unitInterval),
      (binomial N p).real {k | Even k} = (1 + (1 - 2 * (p : ℝ)) ^ N) / 2 ∧
      (binomial N p).real {k | Odd k} = (1 - (1 - 2 * (p : ℝ)) ^ N) / 2) ∧
    ((p_e : ℝ) = (1 + (1 - (f_p : ℝ) * f_q) ^ (M - 1)) / 2 ∧
      (p_o : ℝ) = (1 - (1 - (f_p : ℝ) * f_q) ^ (M - 1)) / 2 ∧
      ∀ b : Bool,
        ((Measure.pi fun _ : Fin (M - 1) => bernoulliMeasure true false q).prod
          (Measure.pi fun _ : Fin (M - 1) => bernoulliMeasure true false f_p)).real
          {z | stored b true z.1 z.2 = true} = if b then (p_e : ℝ) else (p_o : ℝ)) ∧
    (∀ (d : ℕ) (i : Fin d) (b : Bool),
      0 < (bernoulliMeasure true false q).real {b} * (f_w : ℝ) →
      (cond (sampleLaw (M - 1) d f_p q f_w) {z | z.1 = b ∧ (z.2.2 i).1 = true}).real
        {z | stored z.1 (z.2.2 i).1 z.2.1 (z.2.2 i).2 = true} =
          if b then (p_e : ℝ) else (p_o : ℝ)) ∧
    (∀ (d : ℕ) (b : Bool) (v_th : ℝ),
      HasLaw (inputCount (fun _ : Fin d => true))
        (binomial d (f_w * (if b then p_e else p_o)))
        (independentSynapses M d f_p f_q f_w b) ∧
      firingEstimate M d f_p f_q f_w b v_th =
        1 - (binomial d (f_w * (if b then p_e else p_o))).real
          {k : ℕ | (k : ℝ) ≤ v_th}) ∧
    (∀ (m : ℕ) (v_th : ℝ),
      (independentReplayLaw M m f_p f_q f_w).real
        {z | v_th < (inputCount z.1 (if z.2.1 then z.2.2.1 else z.2.2.2) : ℝ)} =
      ∑ d ∈ Finset.range (m + 1), (m.choose d : ℝ) * (f_p : ℝ) ^ d *
        (1 - (f_p : ℝ)) ^ (m - d) *
        ((f_q : ℝ) / 2 * firingEstimate M d f_p f_q f_w true v_th +
          (1 - (f_q : ℝ) / 2) * firingEstimate M d f_p f_q f_w false v_th)) ∧
    ((0 < (f_p : ℝ) * f_q ∧ (f_p : ℝ) * f_q < 1) →
      (1 / 2 : ℝ) < p_e ∧ (p_o : ℝ) < 1 / 2 ∧
      (p_e : ℝ) - p_o = (1 - (f_p : ℝ) * f_q) ^ (M - 1) ∧
      (theta true (f_p * q) M : ℝ) - theta false (f_p * q) M =
        (1 - (f_p : ℝ) * f_q) * ((p_e : ℝ) - p_o) ∧
      Filter.Tendsto
        (fun K : ℕ => (theta true (f_p * q) (K - 1) : ℝ) -
          theta false (f_p * q) (K - 1)) Filter.atTop (nhds 0) ∧
      ∀ (d : ℕ) (v_th : ℝ),
        firingEstimate M d f_p f_q f_w false v_th ≤
          firingEstimate M d f_p f_q f_w true v_th) ∧
    (∀ r : unitInterval,
      ((bernoulliMeasure true false r).prod
        (bernoulliMeasure true false (updateRate 1))).real
        {z | z.1 ^^ z.2 = true} = 1 / 2)

end WantedExt.Biology.BinaryBTSPWanted
