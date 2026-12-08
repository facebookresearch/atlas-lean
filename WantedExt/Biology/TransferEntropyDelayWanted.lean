/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import MathlibExt.InformationTheory.MeasureConditionalMutualInformation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Order.Filter.Extr

/-! # Interaction delays from self-prediction-optimal transfer entropy -/

@[expose] public section

namespace WantedExt.Biology.TransferEntropyDelayWanted

open MeasureTheory
open scoped ENNReal ProbabilityTheory

/-- The delay state `(Z t, Z (t - 1), …, Z (t - d + 1))`. -/
def delayState {Ω α : Type*} (Z : ℤ → Ω → α) (d : ℕ) (t : ℤ)
    (ω : Ω) : Fin d → α :=
  fun i ↦ Z (t - (i.val : ℤ)) ω

/-- Every finite block of the process's future is conditionally independent of every finite
block of its own past given its current delay state. -/
def OwnFutureSufficient
    {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    (μ : ProbabilityMeasure Ω) (Z : ℤ → Ω → α) (d : ℕ) : Prop :=
  ∀ (t : ℤ) (n m : ℕ),
    InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦ (delayState Z d t ω,
      ((fun (i : Fin m) ↦ Z (t + 1 + (i.val : ℤ)) ω), delayState Z n (t - 1) ω)))).toMeasure = 0

/-- Self-prediction-optimal transfer entropy `I(Y t; X-state (t - u) | Y-state (t - 1))`.
The target conditioning state is at lag one for every source lag. -/
noncomputable def transferEntropySPO
    {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : ProbabilityMeasure Ω) (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (dx dy : ℕ) (t : ℤ) (u : ℕ) : ℝ≥0∞ :=
  InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦ (delayState Y dy (t - 1) ω,
    (Y t ω, delayState X dx (t - (u : ℤ)) ω)))).toMeasure

/-- For jointly stationary processes with sufficient delay states and a single positive
interaction delay `δ`, self-prediction-optimal transfer entropy is largest at `δ` among positive
integer source lags. Thus `δ` is a maximizer, and a unique maximizer recovers `δ`.

Observation spaces are standard Borel, including real-valued observations; state dimensions
are finite but observation alphabets need not be finite. Conditional mutual information uses
regular conditional laws and KL divergence in nats, allowing infinite values. All joint laws
come from the same probability space.

The single-delay hypothesis states that, given the source state at `t - δ` and the target state
at `t - 1`, the target sample is conditionally independent of every finite selection of source
samples strictly before `t`. No independence or absence of coupling from `Y` back to `X` is
assumed.

Wibral et al. state Theorem 1 for two coupled systems with a single interaction delay `δ` in their
causal graph: the self-prediction-optimal transfer entropy is maximal when the delay parameter `u`
equals `δ`. Their proof derives this from a d-separation in that graph; the statement here assumes
the corresponding conditional independence instead of the causal graph.

Sources: M. Wibral et al., "Measuring information-transfer delays", PLoS ONE 8(2) (2013), e55809,
Theorem 1 and Methods, Eqs. (6)–(12), https://doi.org/10.1371/journal.pone.0055809;
T. Schreiber, "Measuring information transfer", Physical Review Letters 85 (2000), 461–464,
https://doi.org/10.1103/PhysRevLett.85.461. -/
public theorem_wanted transferEntropySPO_maximal_at_interactionDelay
    {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α]
    [MeasurableSpace β] [StandardBorelSpace β]
    (μ : ProbabilityMeasure Ω) (X : ℤ → Ω → α) (Y : ℤ → Ω → β)
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (dx dy δ : ℕ) (hdx : 0 < dx) (hdy : 0 < dy) (hδ : 0 < δ)
    (hstationary : ∀ (n : ℕ) (s : Fin n → ℤ) (r : ℤ),
      μ.map (fun ω (i : Fin n) ↦ (X (s i + r) ω, Y (s i + r) ω)) =
        μ.map (fun ω (i : Fin n) ↦ (X (s i) ω, Y (s i) ω)))
    (hXstate : OwnFutureSufficient μ X dx)
    (hYstate : OwnFutureSufficient μ Y dy)
    (hsingleDelay : ∀ (t : ℤ) (n : ℕ) (s : Fin n → ℤ), (∀ i, s i < t) →
      InformationTheory.conditionalMutualInformation (μ.map (fun ω ↦
        ((delayState X dx (t - (δ : ℤ)) ω, delayState Y dy (t - 1) ω),
          (Y t ω, fun (i : Fin n) ↦ X (s i) ω)))).toMeasure = 0) :
    ∀ t : ℤ,
      (∀ u : ℕ, 0 < u →
        transferEntropySPO μ X Y dx dy t u ≤ transferEntropySPO μ X Y dx dy t δ) ∧
      (δ ∈ {u : ℕ | 0 < u ∧ IsMaxOn (transferEntropySPO μ X Y dx dy t)
        {v : ℕ | 0 < v} u}) ∧
      ((∃! u : ℕ, 0 < u ∧ IsMaxOn (transferEntropySPO μ X Y dx dy t)
        {v : ℕ | 0 < v} u) →
        ∀ u : ℕ, 0 < u → IsMaxOn (transferEntropySPO μ X Y dx dy t)
          {v : ℕ | 0 < v} u → u = δ)

end WantedExt.Biology.TransferEntropyDelayWanted
