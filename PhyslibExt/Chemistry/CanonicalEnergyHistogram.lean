/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Canonical probabilities from an energy histogram

`PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram` is the
intended destination name for the theorem proved here. The theorem groups canonical weights
and mean energy by label counts, relates labels to energy events, and proves that empty labels
have probability zero. Its interface remains in the `WantedExt.StatisticalMechanics` namespace.

## Main results

- `PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram` (destination name)

Sources: David Tong, *Statistical Physics*,
[§1.3.1, equations (1.21)–(1.22)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1),
[§1.3.2, Energy and Fluctuations]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS2), and
[A Comment on the Microcanonical vs Canonical Ensembles, following equation (1.31)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSSx3).
-/

@[expose] public section

open scoped BigOperators

namespace PhyslibExt.StatisticalMechanics

private lemma sum_by_label {X : Type*} [Fintype X] (K : ℕ) (b : X → Fin K)
    (f : Fin K → ℝ) :
    (∑ x, f (b x)) =
      ∑ j, ((Finset.univ.filter fun x => b x = j).card : ℝ) * f j := by
  classical
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ b f).symm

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
public theorem canonical_probabilities_from_energy_histogram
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
    := by
  classical
  have _ := hK
  have _ := hβ
  dsimp only
  have hfiber (j : Fin K) :
      (∑ x ∈ Finset.univ.filter (fun x => b x = j),
        Chemistry.FiniteEnsembles.boltzmannProb E β x) =
      ((Finset.univ.filter fun x => b x = j).card : ℝ) *
        Real.exp (-β * e j) / Chemistry.FiniteEnsembles.partitionFunction E β := by
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x => b x = j),
          Real.exp (-β * e j) / Chemistry.FiniteEnsembles.partitionFunction E β := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Chemistry.FiniteEnsembles.boltzmannProb, hE x, (Finset.mem_filter.mp hx).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  refine ⟨?_, Chemistry.FiniteEnsembles.partitionFunction_pos E β, hfiber, ?_, ?_, ?_, ?_⟩
  · rw [Chemistry.FiniteEnsembles.partitionFunction]
    simp_rw [hE]
    exact sum_by_label K b (fun j => Real.exp (-β * e j))
  · rw [Chemistry.FiniteEnsembles.meanEnergy_eq_div]
    congr 1
    simp_rw [hE]
    simpa only [mul_assoc] using sum_by_label K b (fun j => e j * Real.exp (-β * e j))
  · intro he j
    refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
    rw [hE x]
    exact ⟨congrArg e, fun h => he h⟩
  · intro a
    symm
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x => E x = a),
        b x ∈ Finset.univ.filter (fun j => e j = a) := by
      intro x hx
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← hE x] using hx
    have hsum := Finset.sum_fiberwise_of_maps_to hmaps
      (Chemistry.FiniteEnsembles.boltzmannProb E β)
    calc
      _ = ∑ j ∈ Finset.univ.filter (fun j => e j = a),
          ∑ x ∈ (Finset.univ.filter (fun x => E x = a)).filter (fun x => b x = j),
            Chemistry.FiniteEnsembles.boltzmannProb E β x := by
        refine Finset.sum_congr rfl fun j hj => ?_
        refine Finset.sum_congr ?_ fun _ _ => rfl
        apply Finset.ext
        intro x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          exact ⟨by rw [hE x, hx, (Finset.mem_filter.mp hj).2], hx⟩
        · exact And.right
      _ = _ := hsum
  · intro j hj
    rw [hfiber, hj]
    simp

end PhyslibExt.StatisticalMechanics
