/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.NeuralComputability

/-!
# Tests for neural computability and Boltzmann membrane potentials

A two-neuron Boltzmann distribution has unit symmetric off-diagonal coupling,
zero diagonal, and biases two and three. Each neuron spikes once, at times one
and two respectively, and the window lasts two steps. The examples apply
`WantedExt.Biology.NeuralComputabilityWanted.neural_computability_iff_linear_potential`
to establish neural computability, derive uniqueness, and recover both neurons'
potentials before any spike, at a window's inclusive start, while both windows
are active, at the first window's exclusive endpoint, and after both expire.

Source: L. Buesing, J. Bill, B. Nessler, and W. Maass, "Neural dynamics as sampling: a model for
stochastic computation in recurrent networks of spiking neurons", PLoS Computational Biology
7:e1002211 (2011), Results, "Neural sampling" and "Neural sampling in discrete time", Theorem 1,
equations (4)–(10). DOI: https://doi.org/10.1371/journal.pcbi.1002211.
-/

public section

namespace DomainsTest.Biology.NeuralComputability

open WantedExt.Biology.NeuralComputabilityWanted

private def weights (i j : Fin 2) : ℝ := if i = j then 0 else 1
private def bias (i : Fin 2) : ℝ := if i = 0 then 2 else 3
private noncomputable def partition : ℝ :=
  ∑ x : Fin 2 → Bool, Real.exp (boltzmannScore weights bias x)
private noncomputable def mass (x : Fin 2 → Bool) : ℝ :=
  Real.exp (boltzmannScore weights bias x) / partition
private def spikes (t : ℕ) (i : Fin 2) : Bool := decide (t = i.val + 1)
private def latest (t : ℕ) (i : Fin 2) : Option ℕ :=
  if i.val + 1 ≤ t then some (i.val + 1) else none
private def configuration (t : ℕ) (i : Fin 2) : Bool := spikeWindow 2 (latest t i) t
private noncomputable def potential (t : ℕ) (k : Fin 2) : ℝ :=
  bias k + ∑ i, rectangularPotential 2 (weights k i) (latest t i) t

private lemma partition_pos : 0 < partition :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private lemma mass_positive (x : Fin 2 → Bool) : 0 < mass x :=
  div_pos (Real.exp_pos _) partition_pos

private lemma mass_normalized : ∑ x : Fin 2 → Bool, mass x = 1 := by
  simp only [mass, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ partition_pos.ne'

private lemma latest_valid :
    ∀ t i, IsLatestSpike (fun s => spikes s i) t (latest t i) := by
  intro t i
  unfold latest
  split_ifs with h
  · refine ⟨h, by simp [spikes], ?_⟩
    intro r hr _
    simp only [spikes, decide_eq_false_iff_not]
    omega
  · intro s hs
    simp only [spikes, decide_eq_false_iff_not]
    omega

private lemma characterization (u : ℕ → Fin 2 → ℝ) :
    NeuralComputabilityCondition mass configuration u ↔
      (∀ t k, u t k = bias k + ∑ i, weights k i * (configuration t i).toNat) ∧
      (∀ t k, u t k = potential t k) := by
  exact neural_computability_iff_linear_potential 2 2 (by norm_num) mass partition
    partition_pos weights bias configuration spikes latest u mass_positive mass_normalized
    (fun _ => rfl) (by intro i j; simp [weights, eq_comm])
    (by intro i; simp [weights]) latest_valid (fun _ _ => rfl)

example : NeuralComputabilityCondition mass configuration potential := by
  let u := fun t k => Real.log (coordinateConditionalProbability mass (configuration t) k true /
    coordinateConditionalProbability mass (configuration t) k false)
  have hu : NeuralComputabilityCondition mass configuration u := fun _ _ => rfl
  have heq : u = potential := funext fun t => funext fun k =>
    ((characterization u).mp hu).2 t k
  apply (characterization potential).mpr
  simpa only [heq] using (characterization u).mp hu

example (u v : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u)
    (hv : NeuralComputabilityCondition mass configuration v) : u = v := by
  funext t k
  exact (((characterization u).mp hu).2 t k).trans
    (((characterization v).mp hv).2 t k).symm

example (u : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u) :
    u 0 0 = 2 ∧ u 0 1 = 3 := by
  have h := ((characterization u).mp hu).2
  convert And.intro (h 0 0) (h 0 1) using 1 <;>
    norm_num [potential, bias, weights, latest, rectangularPotential, Fin.sum_univ_two]

example (u : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u) :
    u 1 0 = 2 ∧ u 1 1 = 4 := by
  have h := ((characterization u).mp hu).2
  convert And.intro (h 1 0) (h 1 1) using 1 <;>
    norm_num [potential, bias, weights, latest, rectangularPotential, Fin.sum_univ_two]

example (u : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u) :
    u 2 0 = 3 ∧ u 2 1 = 4 := by
  have h := ((characterization u).mp hu).2
  convert And.intro (h 2 0) (h 2 1) using 1 <;>
    norm_num [potential, bias, weights, latest, rectangularPotential, Fin.sum_univ_two]

example (u : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u) :
    u 3 0 = 3 ∧ u 3 1 = 3 := by
  have h := ((characterization u).mp hu).2
  convert And.intro (h 3 0) (h 3 1) using 1 <;>
    norm_num [potential, bias, weights, latest, rectangularPotential, Fin.sum_univ_two]

example (u : ℕ → Fin 2 → ℝ) (hu : NeuralComputabilityCondition mass configuration u) :
    u 4 0 = 2 ∧ u 4 1 = 3 := by
  have h := ((characterization u).mp hu).2
  convert And.intro (h 4 0) (h 4 1) using 1 <;>
    norm_num [potential, bias, weights, latest, rectangularPotential, Fin.sum_univ_two]

end DomainsTest.Biology.NeuralComputability
