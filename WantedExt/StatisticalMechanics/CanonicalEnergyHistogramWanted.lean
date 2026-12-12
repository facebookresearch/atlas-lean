/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.FiniteEnsembles

/-! # Canonical probabilities from an energy histogram -/

@[expose] public section

open scoped BigOperators

namespace WantedExt.StatisticalMechanics

/-- Canonical probabilities from an energy histogram. For a finite nonempty type of
microstates `X`, a positive number `K` of labels, a label map `b : X → Fin K`, and energies
`E x = e (b x)` at inverse temperature `β > 0`, let `g j` count all states with label `j`.
Then `Z = ∑ j, g j * exp (-β * e j) > 0`, the probability of label `j` is
`g j * exp (-β * e j) / Z`, and the mean energy is
`(∑ j, g j * e j * exp (-β * e j)) / Z`.

If `e` is injective, the probability of label `j` equals the probability of energy `e j`.
For arbitrary `e`, the probability of any energy is the sum of the probabilities of all
labels with that energy. An empty label has probability zero; no count occurs in a
denominator. All identities are exact finite sums over the whole state space.

Tong's version sums over distinct energy levels, `Z = ∑_{E_i} Ω(E_i) exp (-β E_i)`, after
equation (1.31). This statement instead groups by an arbitrary finite label on which the energy
is constant, so one energy level may be split across several labels and its degeneracy need not
equal any single label's count.

Sources: David Tong, *Statistical Physics*,
[§1.3.1, equations (1.21)–(1.22)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1),
[§1.3.2, Energy and Fluctuations]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS2), and
[A Comment on the Microcanonical vs Canonical Ensembles, following equation (1.31)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSSx3).
Regrouping uses the finite-sum fiber identities `Finset.sum_fiberwise` and
`Finset.sum_fiberwise'`. -/
public theorem_wanted canonical_probabilities_from_energy_histogram
    {X : Type*} [Fintype X] [Nonempty X]
    (K : ℕ) (hK : 0 < K) (b : X → Fin K) (e : Fin K → ℝ) (E : X → ℝ)
    (hE : ∀ x, E x = e (b x)) (β : ℝ) (hβ : 0 < β) :
    letI : DecidableEq ℝ := Classical.decEq ℝ
    let g : Fin K → ℕ := fun j => (Finset.univ.filter fun x => b x = j).card
    let Z := Chemistry.FiniteEnsembles.partitionFunction E β
    let p := Chemistry.FiniteEnsembles.boltzmannProb E β
    (Z = ∑ j, (g j : ℝ) * Real.exp (-β * e j)) ∧
    (0 < Z) ∧
    (∀ j : Fin K, (∑ x ∈ Finset.univ.filter (fun x => b x = j), p x) =
      (g j : ℝ) * Real.exp (-β * e j) / Z) ∧
    (Chemistry.FiniteEnsembles.meanEnergy E β =
      (∑ j, (g j : ℝ) * e j * Real.exp (-β * e j)) / Z) ∧
    (Function.Injective e → ∀ j : Fin K,
      (∑ x ∈ Finset.univ.filter (fun x => b x = j), p x) =
        ∑ x ∈ Finset.univ.filter (fun x => E x = e j), p x) ∧
    (∀ a : ℝ, (∑ x ∈ Finset.univ.filter (fun x => E x = a), p x) =
      ∑ j ∈ Finset.univ.filter (fun j => e j = a),
        ∑ x ∈ Finset.univ.filter (fun x => b x = j), p x) ∧
    (∀ j : Fin K, g j = 0 →
      (∑ x ∈ Finset.univ.filter (fun x => b x = j), p x) = 0)

end WantedExt.StatisticalMechanics
