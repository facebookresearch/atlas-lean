/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.KPairwiseMaxEntSpiking

/-! # Checks of the K-pairwise spiking model -/

open Finset NeuralSpiking

-- Silence is the only pattern when there are no cells, even for nonzero count potential.
example (V : Fin 1 → ℝ) : kPairwiseLaw (n := 0) 0 0 V ∅ = 1 := by
  have hu : (univ : Finset (Pattern 0)) = {∅} := by decide
  simpa only [hu, sum_singleton] using sum_kPairwiseLaw (n := 0) 0 0 V

-- A two-cell recording with a single pair: the coupling enters once, not twice.
example (u : ℝ) : pairwiseScore (n := 2) 0 (fun _ => u) univ = u := by
  have h : (univ : Finset (CellPair 2)) = {⟨(0, 1), by decide⟩} := by decide
  simp [pairwiseScore, h]

-- With zero parameters all patterns of three cells, not all counts, are equally likely.
example (s : Pattern 3) : pairwiseLaw 0 0 s = 1 / 8 := by
  norm_num [pairwiseLaw, kPairwiseLaw, Real.softmax, energy, pairwiseScore, Pattern,
    Fintype.card_finset]

-- The count-zero constraint fixes the measured silence probability even at the boundary.
example {n : ℕ} (p : Pattern n → ℝ) (h : Fin n → ℝ) (J : CellPair n → ℝ)
    (V : Fin (n + 1) → ℝ) (hc : countMass p = countMass (kPairwiseLaw h J V)) :
    p ∅ = kPairwiseLaw h J V ∅ := by
  simpa using congrFun hc 0

-- Given that every other cell is silent, neither the pair terms nor their coefficients enter.
example {n : ℕ} (i : Fin n) (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    kPairwiseLaw h J V {i} / (kPairwiseLaw h J V {i} + kPairwiseLaw h J V ∅) =
      Real.sigmoid (h i + V (spikeCount {i}) - V (spikeCount ∅)) := by
  simpa using conditional_spike_probability h J V i ∅ (notMem_empty i)

-- All-firing data with no silent observations cannot have its count histogram fit exactly:
-- every finite parameter vector gives positive mass to silence.
example {n : ℕ} (p : Pattern n → ℝ) (hsilent : p ∅ = 0) :
    ¬ ∃ (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ),
      ∀ k, countMass p k = countMass (kPairwiseLaw h J V) k := by
  rintro ⟨h, J, V, hc⟩
  have hz := hc 0
  simp only [countMass_zero, hsilent] at hz
  exact (kPairwiseLaw_pos h J V ∅).ne' hz.symm

-- Two statistics constant across patterns destroy identifiability, not existence of a fit.
example {n : ℕ} (p : Pattern n → ℝ) (hp : ∀ s, 0 < p s) (hs : ∑ s, p s = 1) :
    ∃ g : Fin 2 → ℝ, ∀ i : Fin 2, (fun _ : Pattern n => (i.val : ℝ)) ⬝ᵥ p =
      (fun _ : Pattern n => (i.val : ℝ)) ⬝ᵥ featureLaw (fun _ j => (j.val : ℝ)) g := by
  exact exists_featureLaw_fit (fun _ (j : Fin 2) => (j.val : ℝ)) p hp hs

-- Both a field offset and a potential offset cancel, without setting the baseline V(0) to zero.
example {n : ℕ} (h : Fin n → ℝ) (J : CellPair n → ℝ) (V : Fin (n + 1) → ℝ) :
    kPairwiseLaw (fun i => h i - 2) J (fun k => V k + 2 * (k.val : ℝ) + 7) =
      kPairwiseLaw h J V := kPairwiseLaw_affine_gauge h J V 2 7
