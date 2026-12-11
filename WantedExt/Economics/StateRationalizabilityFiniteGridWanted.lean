/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

@[expose] public section

namespace WantedExt.Economics.StateRationalizabilityFiniteGridWanted

def upperBoundary (s : ℕ) (B : Set (Fin s → ℝ)) : Set (Fin s → ℝ) :=
  {x ∈ B | ¬∃ x' ∈ B, (∀ i, x i ≤ x' i) ∧ x' ≠ x}

def downwardExtension (s : ℕ) (B : Set (Fin s → ℝ)) : Set (Fin s → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∃ x ∈ B, ∀ i, y i ≤ x i}

def grid (R : Finset ℝ) (s : ℕ) : Set (Fin s → ℝ) :=
  {z | ∀ i, z i ∈ R}

/-- **State rationalizability can be tested on a finite grid.** With `s ≥ 1` states, a
dataset of compact constraint sets `B t` in the nonnegative orthant with chosen bundles
`x t ∈ B t`, aggregators `φ · t` continuous and strictly increasing on the orthant, and
a finite grid base `R ⊆ ℝ₊` containing `0` and every observed coordinate `x t i` (so
`grid R s = R ^ s` contains every `x t`): if the dataset is rationalizable with a
continuous strictly increasing Bernoulli function `u : ℝ₊ → ℝ₊`, then `u` satisfies the
weak grid inequality on `downwardExtension s (B t) ∩ grid R s` and the strict grid
inequality off `upperBoundary s (B t)`; conversely, if some strictly increasing
`ū : R → ℝ₊` satisfies both grid inequalities, some continuous strictly increasing
Bernoulli function extending `ū` rationalizes the dataset.

Source: M. Polisson, J. K.-H. Quah and L. Renou, "Revealed preferences over risk and
uncertainty", _American Economic Review_ 110(6) (2020), 1782–1820,
`https://doi.org/10.1257/aer.20180210`, Section I.A, Theorem 1 (conditions (6) and (7)
and the grid (5); Section I for the dataset, upper boundary, downward extension and
rationalizability (2)). -/
theorem_wanted stateRationalizability_finiteGrid
    (s T : ℕ) (hs : 1 ≤ s)
    (B : Fin T → Set (Fin s → ℝ))
    (x : Fin T → Fin s → ℝ)
    (hB_compact : ∀ t, IsCompact (B t))
    (hB_nonneg : ∀ t, B t ⊆ {z | ∀ i, 0 ≤ z i})
    (hx_mem : ∀ t, x t ∈ B t)
    (φ : (Fin s → ℝ) → Fin T → ℝ)
    (hφ_cont : ∀ t, ContinuousOn (fun z => φ z t) {z | ∀ i, 0 ≤ z i})
    (hφ_mono : ∀ t, ∀ z z' : Fin s → ℝ, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ z' i) →
      (∀ i, z' i ≤ z i) → z' ≠ z → φ z' t < φ z t)
    (R : Finset ℝ)
    (hR_nonneg : ∀ r ∈ R, 0 ≤ r)
    (hR_zero : (0 : ℝ) ∈ R)
    (hR_pts : ∀ t i, x t i ∈ R) :
    (∀ u : ℝ → ℝ, ContinuousOn u {r | 0 ≤ r} → StrictMonoOn u {r | 0 ≤ r} →
      (∀ r, 0 ≤ r → 0 ≤ u r) →
      (∀ t, ∀ y ∈ B t, φ (fun i => u (y i)) t ≤ φ (fun i => u (x t i)) t) →
      ∀ t, (∀ y ∈ downwardExtension s (B t) ∩ grid R s,
          φ (fun i => u (y i)) t ≤ φ (fun i => u (x t i)) t) ∧
        (∀ y ∈ (downwardExtension s (B t) \ upperBoundary s (B t)) ∩ grid R s,
          φ (fun i => u (y i)) t < φ (fun i => u (x t i)) t)) ∧
    (∀ ū : ℝ → ℝ, StrictMonoOn ū ↑R →
      (∀ r ∈ R, 0 ≤ ū r) →
      (∀ t, (∀ y ∈ downwardExtension s (B t) ∩ grid R s,
          φ (fun i => ū (y i)) t ≤ φ (fun i => ū (x t i)) t) ∧
        (∀ y ∈ (downwardExtension s (B t) \ upperBoundary s (B t)) ∩ grid R s,
          φ (fun i => ū (y i)) t < φ (fun i => ū (x t i)) t)) →
      ∃ u : ℝ → ℝ, ContinuousOn u {r | 0 ≤ r} ∧ StrictMonoOn u {r | 0 ≤ r} ∧
        (∀ r, 0 ≤ r → 0 ≤ u r) ∧ (∀ r ∈ R, u r = ū r) ∧
        ∀ t, ∀ y ∈ B t, φ (fun i => u (y i)) t ≤ φ (fun i => u (x t i)) t)

end WantedExt.Economics.StateRationalizabilityFiniteGridWanted
