/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Reproduction and extinction on multilayer contact trees with quarantine

This module states the reproduction-number, extinction, and isolation-threshold theorem for an
epidemic on a locally tree-like multilayer contact network.

## Reference

G. Oliveira, "Early epidemic spread, percolation and Covid-19", Journal of Mathematical Biology
(2020), Sections 2–4, Propositions 1–2, Remarks 3–4, and Theorems 3–4,
https://doi.org/10.1007/s00285-020-01539-1.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Epidemiology.MultilayerQuarantinePercolationWanted

open Filter Set
open scoped BigOperators Topology

/-- A probability generating function represented by its offspring probabilities. -/
structure PGF where
  /-- Probability of exactly `k` offspring. -/
  coeff : ℕ → ℝ
  /-- Offspring probabilities are nonnegative. -/
  coeff_nonneg : ∀ k, 0 ≤ coeff k
  /-- Offspring probabilities sum to one. -/
  hasSum_one : HasSum coeff 1

namespace PGF

/-- Evaluation of a probability generating function. -/
def eval (G : PGF) (x : ℝ) : ℝ := ∑' k : ℕ, G.coeff k * x ^ k

/-- Mean offspring number. -/
def mean (G : PGF) : ℝ := ∑' k : ℕ, (k : ℝ) * G.coeff k

end PGF

/-- First two moments and transmissibility of one contact layer. -/
structure Layer where
  /-- Mean degree in the layer. -/
  mean : ℝ
  /-- Degree variance in the layer. -/
  variance : ℝ
  /-- Independent transmission probability along an edge of the layer. -/
  transmission : ℝ

/-- Data of the multilayer branching approximation and its quarantine mixture. -/
structure Model (ι : Type*) [Fintype ι] where
  /-- Layer parameters. -/
  layer : ι → Layer
  /-- Probability that an infected individual is detected and isolated before transmission. -/
  quarantine : ℝ
  /-- Offspring PGF of patient zero without quarantine. -/
  rootFree : PGF
  /-- Excess-degree offspring PGF without quarantine. -/
  reachedFree : PGF
  /-- Offspring PGF of patient zero with quarantine. -/
  root : PGF
  /-- Excess-degree offspring PGF with quarantine. -/
  reached : PGF
  /-- Quarantine is a probability. -/
  quarantine_mem : quarantine ∈ Icc (0 : ℝ) 1
  /-- Every layer mean is nonnegative. -/
  mean_nonneg : ∀ i, 0 ≤ (layer i).mean
  /-- Every layer variance is nonnegative. -/
  variance_nonneg : ∀ i, 0 ≤ (layer i).variance
  /-- Every layer transmissibility is a probability. -/
  transmission_mem : ∀ i, (layer i).transmission ∈ Icc (0 : ℝ) 1
  /-- The total mean degree is positive. -/
  totalMean_pos : 0 < ∑ i, (layer i).mean
  /-- Isolation replaces every nontrivial root event by zero offspring. -/
  root_quarantine : ∀ x ∈ Icc (0 : ℝ) 1,
    root.eval x = quarantine + (1 - quarantine) * rootFree.eval x
  /-- Isolation replaces every nontrivial excess-degree event by zero offspring. -/
  reached_quarantine : ∀ x ∈ Icc (0 : ℝ) 1,
    reached.eval x = quarantine + (1 - quarantine) * reachedFree.eval x
  /-- Positive free reproduction gives patient zero a positive chance of nonzero offspring. -/
  rootFree_nontrivial : 0 < reachedFree.mean → ∃ k, 0 < k ∧ 0 < rootFree.coeff k

namespace Model

variable {ι : Type*} [Fintype ι]

/-- Total mean degree across contact layers. -/
def totalMean (M : Model ι) : ℝ := ∑ i, (M.layer i).mean

/-- Reproduction number without quarantine, in terms of layer means, variances, and
transmissibilities. -/
def freeR0 (M : Model ι) : ℝ :=
  ∑ j, (M.layer j).transmission * (M.layer j).mean * (1 - 1 / M.totalMean) +
    ∑ j, (M.layer j).transmission * (M.layer j).variance / M.totalMean

/-- Reproduction number after complete isolation with probability `Q`. -/
def R0 (M : Model ι) : ℝ := (1 - M.quarantine) * M.freeR0

/-- Fixed points of the excess-degree offspring PGF in the unit interval. -/
def fixedPoints (M : Model ι) : Set ℝ :=
  {x | x ∈ Icc (0 : ℝ) 1 ∧ M.reached.eval x = x}

/-- Extinction probability for a chain started from an individual reached along an edge. -/
def reachedExtinction (M : Model ι) : ℝ := sInf M.fixedPoints

/-- Extinction probability for the outbreak started from patient zero. -/
def rootExtinction (M : Model ι) : ℝ := M.root.eval M.reachedExtinction

/-- **Reproduction number and extinction on multilayer contact trees with quarantine.** The
reproduction number is the free multilayer value scaled by `1 - Q`.  Outside the deterministic
one-child case, the edge-started extinction probability is the least PGF fixed point, with at most
two fixed points in `[0,1]`; patient-zero extinction is obtained by evaluating its PGF there.
Extinction is certain exactly at or below threshold, and quarantine gives the stated containment
threshold and lower bounds.

Source: Oliveira (2020), Sections 2–4, Propositions 1–2, Remarks 3–4, and Theorems 3–4. -/
theorem_wanted reproduction_extinction_and_quarantine_threshold (M : Model ι)
    (hmean : M.reachedFree.mean = M.freeR0) (hnd : M.reached.eval ≠ id) :
    M.reached.mean = M.R0 ∧
      M.reachedExtinction ∈ Icc (0 : ℝ) 1 ∧
      M.reached.eval M.reachedExtinction = M.reachedExtinction ∧
      (∀ x ∈ M.fixedPoints, M.reachedExtinction ≤ x) ∧
      M.fixedPoints.encard ≤ 2 ∧
      M.rootExtinction = M.root.eval M.reachedExtinction ∧
      (M.R0 ≤ 1 → M.reachedExtinction = 1 ∧ M.rootExtinction = 1) ∧
      (1 < M.R0 → 0 < M.reached.eval 0 →
        M.reachedExtinction ∈ Ioo (0 : ℝ) 1 ∧ M.rootExtinction ∈ Ioo (0 : ℝ) 1) ∧
      M.quarantine ≤ M.reachedExtinction ∧ M.quarantine ≤ M.rootExtinction ∧
      (M.rootExtinction = 1 ↔ M.R0 ≤ 1) ∧
      (0 < M.freeR0 → (M.R0 ≤ 1 ↔ 1 - 1 / M.freeR0 ≤ M.quarantine)) ∧
      (M.freeR0 = 0 → M.reachedExtinction = 1 ∧ M.rootExtinction = 1) ∧
      (M.freeR0 = 3 → (M.R0 ≤ 1 ↔ (2 / 3 : ℝ) ≤ M.quarantine))

end Model

end WantedExt.Biology.Epidemiology.MultilayerQuarantinePercolationWanted
