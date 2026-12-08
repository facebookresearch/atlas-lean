/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace WantedExt.Biology.IndependentMutationOccurrencesWanted

open MeasureTheory
open scoped BigOperators unitInterval

/-- Edges are nonempty binary root paths of lengths `1` through `h`. -/
abbrev Edge (h : ℕ) := (d : Fin h) × (Fin (d.val + 1) → Bool)

def depth {h : ℕ} (e : Edge h) : ℕ := e.1.val + 1

/-- A strict prefix is an earlier edge on the same lineage. -/
def Ancestor {h : ℕ} (a e : Edge h) : Prop :=
  depth a < depth e ∧ (List.ofFn a.2).IsPrefix (List.ofFn e.2)

/-- Each edge has separate mutation and state-choice marks for one target site. -/
abbrev Noise (h : ℕ) := (Edge h × Bool) → unitInterval

/-- Independent uniform marks; further sites can use independent copies of this law. -/
noncomputable def noiseLaw (h : ℕ) : Measure (Noise h) :=
  Measure.pi (fun _ : Edge h × Bool => (volume : Measure unitInterval))

/-- Edge `e` acquires the specified state when its mutation mark is below `p`, its state-choice mark
is below `q`, and no strict ancestor of `e` has a mutation mark below `p`. -/
def Acquires {h : ℕ} (p q : ℝ) (u : Noise h) (e : Edge h) : Prop :=
  (u (e, false) : ℝ) < p ∧ (u (e, true) : ℝ) < q ∧
    ∀ a : Edge h, Ancestor a e → ¬(u (a, false) : ℝ) < p

/-- Number of acquisition edges, excluding descendants that merely inherit the state. -/
noncomputable def occurrenceCount (h : ℕ) (p q : ℝ) (u : Noise h) : ℕ := by
  classical
  exact ∑ e : Edge h, if Acquires p q u e then 1 else 0

noncomputable def expectedOccurrences (h : ℕ) (p q : ℝ) : ℝ :=
  ∫ u, (occurrenceCount h p q u : ℝ) ∂noiseLaw h

/-- Expected independent acquisitions of a specified mutation state on a full binary
lineage tree, starting from an unedited target site, with irreversible mutations.
Mutation trials have probability `p ∈ (0,1)` and independent state-choice trials have
probability `q ∈ [0,1]`. The count satisfies the depth probability, sum and geometric
formulas, the three growth regimes with leaf count `n = 2^h`, proportionality in `q`,
and an interior rise-then-fall profile in `p` for `h ≥ 2`. Monotonicity is non-strict
at `q = 0`, where the expectation is zero, and strict when `q > 0`.

Source: M. G. Jones et al., "Inference of single-cell phylogenies from lineage tracing
data using Cassiopeia", Genome Biology 21 (2020), 92, Methods, "Theoretical analysis
of parallel evolution", Equations (1)–(2), https://doi.org/10.1186/s13059-020-02000-8. -/
public theorem_wanted expected_independent_occurrences (p q : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ (h : ℕ) (e : Edge h),
      (noiseLaw h).real {u | Acquires p q u e} = p * q * (1 - p) ^ (depth e - 1)) ∧
    (∀ h : ℕ, expectedOccurrences h p q =
      ∑ d ∈ Finset.Icc 1 h, (2 : ℝ) ^ d * p * q * (1 - p) ^ (d - 1)) ∧
    (p ≠ 1 / 2 → ∀ h : ℕ, expectedOccurrences h p q =
      2 * p * q * ((2 - 2 * p) ^ h - 1) / (1 - 2 * p)) ∧
    (p = 1 / 2 → ∀ h : ℕ,
      expectedOccurrences h p q = 2 * p * q * h ∧
      expectedOccurrences h p q = q * h) ∧
    (1 / 2 < p → ∀ h : ℕ, expectedOccurrences h p q ≤ 2 * p * q / (2 * p - 1)) ∧
    (p = 1 / 2 → Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h p q)
      (fun h : ℕ => Real.log ((2 : ℝ) ^ h))) ∧
    (p < 1 / 2 → Asymptotics.IsBigO Filter.atTop
      (fun h : ℕ => expectedOccurrences h p q)
      (fun h : ℕ => Real.rpow ((2 : ℝ) ^ h)
        (Real.log (2 - 2 * p) / Real.log 2))) ∧
    (∀ (h : ℕ) (q' : ℝ), 0 ≤ q' → q' ≤ 1 →
      expectedOccurrences h p q' = q' * expectedOccurrences h p 1) ∧
    (∀ h : ℕ, 2 ≤ h → ∃ peak ∈ Set.Ioo (0 : ℝ) 1,
      MonotoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
      AntitoneOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1) ∧
      (0 < q →
        StrictMonoOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ioc 0 peak) ∧
        StrictAntiOn (fun r : ℝ => expectedOccurrences h r q) (Set.Ico peak 1))) ∧
    (expectedOccurrences 1 p q = 2 * p * q ∧
      MonotoneOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1) ∧
      (0 < q → StrictMonoOn (fun r : ℝ => expectedOccurrences 1 r q) (Set.Ioo 0 1)))

end WantedExt.Biology.IndependentMutationOccurrencesWanted
