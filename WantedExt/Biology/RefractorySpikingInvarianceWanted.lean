/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Neuroscience.NeuralComputability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Basic

@[expose] public section

namespace WantedExt.Biology.RefractorySpikingInvarianceWanted

def spikeOf {K τ : ℕ} (ζ : Fin K → Fin (τ + 1)) : Fin K → Bool :=
  fun k => decide (ζ k ≠ 0)

noncomputable def jointDistribution {K : ℕ} (p : (Fin K → Bool) → ℝ) (τ : ℕ)
    (ζ : Fin K → Fin (τ + 1)) : ℝ :=
  p (spikeOf ζ) / (τ : ℝ) ^ (∑ k, (spikeOf ζ k).toNat)

noncomputable def singleNeuronKernel {K : ℕ}
    (u : (Fin K → Bool) → Fin K → ℝ) (τ : ℕ) (k : Fin K)
    (ζ ζ' : Fin K → Fin (τ + 1)) : ℝ :=
  if Function.update ζ' k (ζ k) = ζ then
    let s := (ζ k).val
    let s' := (ζ' k).val
    let q := Real.sigmoid (u (spikeOf ζ) k - Real.log (τ : ℝ))
    if s = 0 ∨ s = 1 then
      if s' = τ then q else if s' = 0 then 1 - q else 0
    else
      if s' = s - 1 then 1 else 0
  else 0

def identityKernel {K τ : ℕ} (x y : Fin K → Fin (τ + 1)) : ℝ :=
  if x = y then 1 else 0

noncomputable def kernelComp {K τ : ℕ}
    (P Q : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ)
    (x z : Fin K → Fin (τ + 1)) : ℝ :=
  ∑ y, P x y * Q y z

noncomputable def kernelPow {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) :
    ℕ → (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ
  | 0 => identityKernel
  | n + 1 => kernelComp (kernelPow P n) P

noncomputable def fullKernel {K : ℕ}
    (u : (Fin K → Bool) → Fin K → ℝ) (τ : ℕ) :
    (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ :=
  List.foldl kernelComp identityKernel
    (List.ofFn (fun k : Fin K => singleNeuronKernel u τ k))

def IsInvariantDistribution {K τ : ℕ}
    (π : (Fin K → Fin (τ + 1)) → ℝ)
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∀ y, π y = ∑ x, π x * P x y

def IsIrreducible {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∀ x y, ∃ n, 0 < kernelPow P n x y

def IsAperiodic {K τ : ℕ}
    (P : (Fin K → Fin (τ + 1)) → (Fin K → Fin (τ + 1)) → ℝ) : Prop :=
  ∃ N, ∀ n, N ≤ n → ∀ x y, 0 < kernelPow P n x y

/-- **Invariance of the target distribution under absolutely refractory spiking dynamics.**
Let `p` satisfy the neural computability condition with membrane potentials `u`, and give each
neuron an internal state `ζ k ∈ {0, …, τ}` with spike `z k = 1` iff `ζ k ≠ 0` (that is,
`ζ k ≥ 1`). The single-neuron operator `T^k` changes only `ζ k`: from `{0, 1}` it moves to `τ`
with probability `σ(u - log τ)` and otherwise to `0`; from `≥ 2` it counts down deterministically
by one. If `p z > 0` for all `z`, each `T^k` preserves the joint law `p(ζ)`, the sweep
`T = T^K ∘ ⋯ ∘ T^1` is irreducible and aperiodic, `p(ζ)` is its unique invariant law with
marginal `p` on the spike variables, and spike samples converge to `p` after burn-in. The page
states positivity; normalization is the source's distribution hypothesis, supplied here.
Aperiodicity is stated as primitivity (all large-step transition probabilities positive).

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211. -/
public theorem_wanted target_distribution_invariant_under_refractory_spiking
    (K τ : ℕ) (hτ : 0 < τ)
    (p : (Fin K → Bool) → ℝ)
    (u : (Fin K → Bool) → Fin K → ℝ)
    (hpositive : ∀ x, 0 < p x)
    (hnormalized : ∑ x : Fin K → Bool, p x = 1)
    (hNCC : ∀ z k, u z k = Real.log
      (WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
        p z k true /
        WantedExt.Biology.NeuralComputabilityWanted.coordinateConditionalProbability
        p z k false)) :
    (∀ k, IsInvariantDistribution (jointDistribution p τ)
      (singleNeuronKernel u τ k)) ∧
    IsIrreducible (fullKernel u τ) ∧
    IsAperiodic (fullKernel u τ) ∧
    IsInvariantDistribution (jointDistribution p τ) (fullKernel u τ) ∧
    (∀ π', (∀ x, 0 ≤ π' x) → ∑ x, π' x = 1 →
      IsInvariantDistribution π' (fullKernel u τ) →
      π' = jointDistribution p τ) ∧
    (∀ z, p z = ∑ ζ,
      (if spikeOf ζ = z then jointDistribution p τ ζ else 0)) ∧
    (∀ x ζ, Filter.Tendsto (fun n => kernelPow (fullKernel u τ) n x ζ)
      Filter.atTop (nhds (jointDistribution p τ ζ))) ∧
    (∀ x z, Filter.Tendsto
      (fun n => ∑ ζ,
        (if spikeOf ζ = z then kernelPow (fullKernel u τ) n x ζ else 0))
      Filter.atTop (nhds (p z)))

end WantedExt.Biology.RefractorySpikingInvarianceWanted
