/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace WantedExt.Biology.IslandMigrationSelectionWanted

open Filter Set
open scoped Topology

/-- **Migration–selection balance on an island.** A haploid island population receives
immigrants from a continent fixed for allele `a`. On the island `A` has fitness `1` and `a`
fitness `1 - s` with `0 < s ≤ 1`; each generation selection acts and then a fraction
`m ∈ (0, 1]` of the island population is replaced by immigrants, the case `m = s = 1` being
excluded. The frequency `p` of `A` then follows `p' = p (1 - m) / (1 - (1 - p) s)`, whose
denominator is positive whenever `s < 1` or `p > 0`.

* If `m < s`, the interior equilibrium is `p_e = 1 - m / s ∈ (0, 1)`, and from every
  `p₀ ∈ (0, 1]` the iterates converge to `p_e` monotonically.
* If `m ≥ s`, the iterates converge to `0` from every `p₀ ∈ [0, 1]`.
* If `m = 1`, every iterate after the first is `0`.

Source: J. Felsenstein, Theoretical Evolutionary Genetics (GENOME 562 course text, University of
Washington, version of December 2019), Section IV.8, "Migration vs. Selection: Patches of
Adaptation", equations (IV-23)–(IV-26), pp. 186–188,
https://felsenst.github.io/pgbook/pgbook.pdf. -/
public theorem_wanted island_migrationSelection_balance (s m : ℝ) (hs : 0 < s) (hs_le : s ≤ 1)
    (hm : 0 < m) (hm_le : m ≤ 1) (hne : ¬(m = 1 ∧ s = 1)) :
    (∀ p ∈ Icc (0 : ℝ) 1, (s < 1 ∨ 0 < p) → 0 < 1 - (1 - p) * s) ∧
    (m < s →
      1 - m / s ∈ Ioo (0 : ℝ) 1 ∧
      (1 - m / s) * (1 - m) / (1 - (1 - (1 - m / s)) * s) = 1 - m / s ∧
      ∀ p₀ ∈ Ioc (0 : ℝ) 1,
        (Monotone (fun t : ℕ => (fun p => p * (1 - m) / (1 - (1 - p) * s))^[t] p₀) ∨
          Antitone (fun t : ℕ => (fun p => p * (1 - m) / (1 - (1 - p) * s))^[t] p₀)) ∧
        Tendsto (fun t : ℕ => (fun p => p * (1 - m) / (1 - (1 - p) * s))^[t] p₀) atTop
          (𝓝 (1 - m / s))) ∧
    (s ≤ m → ∀ p₀ ∈ Icc (0 : ℝ) 1,
      Tendsto (fun t : ℕ => (fun p => p * (1 - m) / (1 - (1 - p) * s))^[t] p₀) atTop (𝓝 0)) ∧
    (m = 1 → ∀ p₀ : ℝ, ∀ t : ℕ, 1 ≤ t →
      (fun p => p * (1 - m) / (1 - (1 - p) * s))^[t] p₀ = 0)

end WantedExt.Biology.IslandMigrationSelectionWanted
