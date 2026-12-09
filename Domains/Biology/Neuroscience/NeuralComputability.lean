/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Neural computability and Boltzmann membrane potentials

The definitions
`WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability`,
`WantedExt.Biology.NeuralComputabilityWanted.NeuralComputabilityCondition`, and
`WantedExt.Biology.NeuralComputabilityWanted.boltzmannScore` describe conditional masses,
conditional log-odds, and a binary Boltzmann score. The definitions
`WantedExt.Biology.NeuralComputabilityWanted.IsLatestSpike`,
`WantedExt.Biology.NeuralComputabilityWanted.spikeWindow`, and
`WantedExt.Biology.NeuralComputabilityWanted.rectangularPotential` describe latest spikes
and rectangular contributions with the discrete window `s ≤ t ∧ t < s + τ`.

## Main results

`WantedExt.Biology.NeuralComputabilityWanted.neural_computability_iff_linear_potential`
characterizes neural computability by both the weighted configuration and rectangular
potential formulas, for a strictly positive normalized Boltzmann mass with positive
normalizing constant, symmetric weights with zero diagonal, positive window duration,
valid latest-spike histories, and configurations agreeing with the spike window.
The proof cancels conditional denominators, computes the change in Boltzmann score,
and identifies weighted window bits with rectangular contributions.

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211.
-/

@[expose] public section

namespace WantedExt.Biology.NeuralComputabilityWanted

/-- For a mass function `p` on configurations `z`, the conditional mass for bit `a` at coordinate
`k` is the mass of `z` with that bit set to `a`, divided by the sum of its masses with that bit set
to true and false. -/
noncomputable def coordinateConditionalProbability {K : ℕ}
    (p : (Fin K → Bool) → ℝ) (z : Fin K → Bool) (k : Fin K) (a : Bool) : ℝ :=
  p (Function.update z k a) /
    (p (Function.update z k true) + p (Function.update z k false))

/-- The neural computability condition: each potential equals its conditional log-odds. -/
def NeuralComputabilityCondition {K : ℕ} (p : (Fin K → Bool) → ℝ)
    (z : ℕ → Fin K → Bool) (u : ℕ → Fin K → ℝ) : Prop :=
  ∀ t k, u t k = Real.log
    (coordinateConditionalProbability p (z t) k true /
      coordinateConditionalProbability p (z t) k false)

/-- For real weights $W_{ij}$, biases $b_i$ and binary coordinates $x_i$ read as real zeros or ones,
the score is $\tfrac12\sum_{i,j} W_{ij}x_i x_j + \sum_i b_i x_i$. -/
noncomputable def boltzmannScore {K : ℕ} (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ)
    (z : Fin K → Bool) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, ∑ j, W i j * (z i).toNat * (z j).toNat) +
    ∑ i, b i * (z i).toNat

/-- A latest spike by time `t`: either none has occurred, or a spike occurred at `s ≤ t`
with no subsequent spike through `t`. -/
def IsLatestSpike (spikes : ℕ → Bool) (t : ℕ) (latestSpike : Option ℕ) : Prop :=
  match latestSpike with
  | none => ∀ s, s ≤ t → spikes s = false
  | some s => s ≤ t ∧ spikes s = true ∧ ∀ r, s < r → r ≤ t → spikes r = false

/-- The spike-window state from the latest spike time, or `none` if no spike has occurred.
The discrete-time convention is `s ≤ t < s + τ`, giving exactly `τ` active time steps. -/
def spikeWindow (τ : ℕ) (latestSpike : Option ℕ) (t : ℕ) : Bool :=
  match latestSpike with
  | none => false
  | some s => decide (s ≤ t ∧ t < s + τ)

/-- A rectangular postsynaptic contribution of amplitude `w` and duration `τ`, evaluated
using the latest presynaptic spike. It is zero when no spike has occurred. -/
noncomputable def rectangularPotential (τ : ℕ) (w : ℝ) (latestSpike : Option ℕ)
    (t : ℕ) : ℝ :=
  match latestSpike with
  | none => 0
  | some s => if s ≤ t ∧ t < s + τ then w else 0

private lemma score_difference {K : ℕ} (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ)
    (z : Fin K → Bool) (k : Fin K) (hsymmetric : ∀ i j, W i j = W j i)
    (hdiagonal : ∀ i, W i i = 0) :
    boltzmannScore W b (Function.update z k true) -
      boltzmannScore W b (Function.update z k false) =
        b k + ∑ i, W k i * (z i).toNat := by
  classical
  have hpair :
      (∑ i, ∑ j, W i j * (Function.update z k true i).toNat *
        (Function.update z k true j).toNat) -
      (∑ i, ∑ j, W i j * (Function.update z k false i).toNat *
        (Function.update z k false j).toNat) =
      2 * ∑ i, W k i * (z i).toNat := by
    calc
      _ = ∑ i, ∑ j,
          (W i j * (Function.update z k true i).toNat *
            (Function.update z k true j).toNat -
          W i j * (Function.update z k false i).toNat *
            (Function.update z k false j).toNat) := by
        simp only [Finset.sum_sub_distrib]
      _ = ∑ i, ∑ j, ((if i = k then W k j * (z j).toNat else 0) +
          (if j = k then W i k * (z i).toNat else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hi : i = k <;> by_cases hj : j = k <;>
          simp [hi, hj, hdiagonal]
      _ = 2 * ∑ i, W k i * (z i).toNat := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_irrel,
          Finset.sum_const_zero, Fintype.sum_ite_eq']
        simp only [hsymmetric k]
        ring
  have hbias :
      (∑ i, b i * (Function.update z k true i).toNat) -
      (∑ i, b i * (Function.update z k false i).toNat) = b k := by
    calc
      _ = ∑ i, (b i * (Function.update z k true i).toNat -
          b i * (Function.update z k false i).toNat) :=
        (Finset.sum_sub_distrib _ _).symm
      _ = ∑ i, if i = k then b i else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = k <;> simp [hi]
      _ = b k := Fintype.sum_ite_eq' k b
  unfold boltzmannScore
  calc
    _ = (1 / 2 : ℝ) *
        ((∑ i, ∑ j, W i j * (Function.update z k true i).toNat *
          (Function.update z k true j).toNat) -
        (∑ i, ∑ j, W i j * (Function.update z k false i).toNat *
          (Function.update z k false j).toNat)) +
        ((∑ i, b i * (Function.update z k true i).toNat) -
        (∑ i, b i * (Function.update z k false i).toNat)) := by ring
    _ = b k + ∑ i, W k i * (z i).toNat := by rw [hpair, hbias]; ring

private lemma conditional_log_odds {K : ℕ} (p : (Fin K → Bool) → ℝ)
    (Z : ℝ) (hZ : 0 < Z) (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ)
    (hpositive : ∀ x, 0 < p x)
    (hboltzmann : ∀ x, p x = Real.exp (boltzmannScore W b x) / Z)
    (hsymmetric : ∀ i j, W i j = W j i) (hdiagonal : ∀ i, W i i = 0)
    (z : Fin K → Bool) (k : Fin K) :
    Real.log (coordinateConditionalProbability p z k true /
      coordinateConditionalProbability p z k false) =
        b k + ∑ i, W k i * (z i).toNat := by
  have hden : p (Function.update z k true) + p (Function.update z k false) ≠ 0 :=
    (add_pos (hpositive _) (hpositive _)).ne'
  unfold coordinateConditionalProbability
  rw [div_div_div_cancel_right₀ hden, hboltzmann, hboltzmann,
    div_div_div_cancel_right₀ hZ.ne', ← Real.exp_sub, Real.log_exp]
  exact score_difference W b z k hsymmetric hdiagonal

private lemma window_contribution (τ : ℕ) (w : ℝ) (latestSpike : Option ℕ)
    (t : ℕ) : w * (spikeWindow τ latestSpike t).toNat =
      rectangularPotential τ w latestSpike t := by
  cases latestSpike with
  | none => simp [spikeWindow, rectangularPotential]
  | some s =>
    by_cases h : s ≤ t ∧ t < s + τ <;> simp [spikeWindow, rectangularPotential, h]

/-- **Neural computability and Boltzmann membrane potentials.** For a strictly positive,
normalized mass function on binary configurations with Boltzmann exponent `boltzmannScore W b`,
positive normalizing constant `Z`, symmetric real weights, and zero diagonal, NCC holds if and
only if every membrane potential is `b k + ∑ i, W k i * z_i`.

Here time is discrete, `τ > 0`, `spikes t i` records whether neuron `i` spikes at time `t`,
and `IsLatestSpike` ensures that `latestSpike t i` is its latest spike up to `t`, or its absence.
The explicit window convention is `s ≤ t < s + τ`.
The equivalent potential is also `b k` plus the sum of rectangular postsynaptic contributions
of amplitude `W k i` and duration `τ`; thus `b k` is the intrinsic baseline excitability.

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211. -/
public theorem neural_computability_iff_linear_potential
    (K τ : ℕ) (hτ : 0 < τ) (p : (Fin K → Bool) → ℝ) (Z : ℝ) (hZ : 0 < Z)
    (W : Fin K → Fin K → ℝ) (b : Fin K → ℝ) (z : ℕ → Fin K → Bool)
    (spikes : ℕ → Fin K → Bool) (latestSpike : ℕ → Fin K → Option ℕ)
    (u : ℕ → Fin K → ℝ)
    (hpositive : ∀ x, 0 < p x) (hnormalized : ∑ x : Fin K → Bool, p x = 1)
    (hboltzmann : ∀ x, p x = Real.exp (boltzmannScore W b x) / Z)
    (hsymmetric : ∀ i j, W i j = W j i) (hdiagonal : ∀ i, W i i = 0)
    (hlatest : ∀ t i, IsLatestSpike (fun s => spikes s i) t (latestSpike t i))
    (hwindow : ∀ t i, z t i = spikeWindow τ (latestSpike t i) t) :
    NeuralComputabilityCondition p z u ↔
      (∀ t k, u t k = b k + ∑ i, W k i * (z t i).toNat) ∧
      (∀ t k, u t k = b k + ∑ i, rectangularPotential τ (W k i) (latestSpike t i) t)
    := by
  have _ := hτ
  have _ := hnormalized
  have _ := hlatest
  have hlinear : NeuralComputabilityCondition p z u ↔
      ∀ t k, u t k = b k + ∑ i, W k i * (z t i).toNat := by
    unfold NeuralComputabilityCondition
    simp only [conditional_log_odds p Z hZ W b hpositive hboltzmann hsymmetric hdiagonal]
  have hrectangular (t : ℕ) (k : Fin K) :
      (∑ i, W k i * (z t i).toNat) =
        ∑ i, rectangularPotential τ (W k i) (latestSpike t i) t := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hwindow, window_contribution]
  constructor
  · intro h
    have h := hlinear.mp h
    exact ⟨h, fun t k => (h t k).trans (congrArg (b k + ·) (hrectangular t k))⟩
  · intro h
    exact hlinear.mpr h.1

end WantedExt.Biology.NeuralComputabilityWanted
