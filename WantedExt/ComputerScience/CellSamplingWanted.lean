/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

def Program.probedAddresses {cells width : Nat} {α : Type u}
    (program : Program cells width α) (memory : Memory cells width) : Finset (Fin cells) :=
  match program with
  | .pure _ => ∅
  | .read address next =>
    insert address ((next (memory address)).probedAddresses memory)
  | .write address value next =>
    insert address (next.probedAddresses (Function.update memory address value))
termination_by structural program

noncomputable def cellSampleProbability {S w : Nat} {A : Type u} (program : Program S w A)
    (memory : Memory S w) (Δ : Nat) : ℝ :=
  let samples := (Finset.univ : Finset (Fin S)).powersetCard Δ
  ((samples.filter fun C => program.probedAddresses memory ⊆ C).card : ℝ) /
    (samples.card : ℝ)

noncomputable def capturedQueries {S w : Nat} {Q A : Type u} [Fintype Q]
    (programs : Q → Program S w A) (memory : Memory S w)
    (C : Finset (Fin S)) : Finset Q := by
  classical
  exact Finset.univ.filter fun q => (programs q).probedAddresses memory ⊆ C

/-- **Cell-sampling lemma.** Fix an actual input `d` to a static cell-probe structure with
`S` cells and at most `t` read/write occurrences per query, and a finite query type `Q`.
For `2 * t ≤ Δ ≤ S`, sampling uniformly among all sets of exactly `Δ` addresses captures
each query with probability at least `((Δ - t) / S) ^ t ≥ (Δ / (2 * S)) ^ t`.
Some such set captures at least `|Q| * (Δ / (2 * S)) ^ t` queries, and each captured query
returns `f (d, q)` on every initial memory agreeing with the actual memory on that set.

`Program.probedAddresses` is the finite set of distinct addresses read or written during
the actual execution: it follows adaptive read branches and updates memory after writes.
Repeated probes appear once in this set, but every occurrence counts toward `t` in
`Program.run`. `cellSampleProbability` is the ratio of the number of `Δ`-address sets
containing this set to the total number of `Δ`-address sets. `capturedQueries` is the finite
set of queries whose actual execution addresses all lie in the sampled set. Agreement on
its initial contents explicitly expresses that its addresses and contents determine answers.

All ratios and cardinality bounds are real. Division by zero is zero and a zeroth power
is one; thus empty memory (`S = Δ = t = 0`), zero probes, zero-width words, and an empty
query type are allowed.

Sources: R. Panigrahy, K. Talwar, and U. Wieder, "Lower Bounds on Near Neighbor Search via
Metric Expansion", FOCS (2010), arXiv:1005.0418; K. G. Larsen, "Higher Cell Probe Lower
Bounds for Evaluating Polynomials", FOCS (2012). -/
theorem_wanted cellSampling {D Q A : Type u} [Fintype Q] (f : D × Q → A)
    (S w t Δ : Nat) (dataStructure : staticCellProbeStructure D Q A f S w t) (d : D)
    (hΔ_lower : 2 * t ≤ Δ) (hΔ_upper : Δ ≤ S) :
    (∀ q : Q, (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ≤
      cellSampleProbability (dataStructure.val.2 q) (dataStructure.val.1 d) Δ) ∧
    ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤ (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ∧
    ∃ C : Finset (Fin S), C.card = Δ ∧
      (Fintype.card Q : ℝ) * ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤
        ((capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C).card : ℝ) ∧
      ∀ q ∈ capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C,
        ∀ memory : Memory S w, (∀ address ∈ C, memory address = dataStructure.val.1 d address) →
          ((dataStructure.val.2 q).run memory).result = f (d, q)

end Cslib.Algorithms.Lean.CellProbe
