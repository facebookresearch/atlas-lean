/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import CSLibExt.Bioinformatics.Assembly.DeBruijn

/-! # The k-mer size selection score for assembly graphs -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.KmerSizeSelectionWanted

open Cslib.Bioinformatics.Assembly.DeBruijn

/-- Score of an assembly graph with `c` contigs and `d` dead ends. -/
noncomputable def graphScore (c d : ℕ) : ℝ :=
  1 / ((c : ℝ) * ((d : ℝ) + 1) ^ 2)

/-- For a nonempty finite set of candidate k-mer sizes, the de Bruijn graph with maximum
score `1 / (c * (d + 1) ^ 2)` can be selected; ties are allowed. Contig and dead-end counts
are supplied as functions of the graph's edge list, with at least one contig per candidate.
Dead ends are contig ends with no outgoing connection.

The score strictly decreases in either count when the contig count is positive. For positive
contig counts, adding one dead end is compensated exactly by reducing the contig count to at
most `c * ((d + 1) / (d + 2)) ^ 2`; equal scores occur exactly at that threshold.
For zero versus one dead end, the three comparisons change at `c' = c / 4`, with
`graphScore 4 0 = graphScore 1 1 = 1 / 4`. All divisions are real-valued.

Source: R. R. Wick, L. M. Judd, C. L. Gorrie and K. E. Holt,
"Unicycler: Resolving bacterial genome assemblies from short and long sequencing reads",
PLoS Computational Biology 13 (2017), e1005595, Design and implementation, "Short-read assembly",
https://doi.org/10.1371/journal.pcbi.1005595. -/
public theorem_wanted graphScore_spec :
    (∀ (α : Type*) (K : Finset ℕ) (s : List α)
        (contigs deadEnds : List (List α × List α) → ℕ),
      let G := fun k => deBruijnEdges k s
      K.Nonempty → (∀ k ∈ K, 1 ≤ contigs (G k)) →
        ∃ k₀ ∈ K, ∀ k ∈ K,
          graphScore (contigs (G k)) (deadEnds (G k)) ≤
            graphScore (contigs (G k₀)) (deadEnds (G k₀))) ∧
      (∀ c c' d : ℕ, 1 ≤ c → c < c' → graphScore c' d < graphScore c d) ∧
      (∀ c d d' : ℕ, 1 ≤ c → d < d' → graphScore c d' < graphScore c d) ∧
      (∀ c c' d : ℕ, 1 ≤ c → 1 ≤ c' →
        (graphScore c d ≤ graphScore c' (d + 1) ↔
          (c' : ℝ) ≤ (c : ℝ) * (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ 2) ∧
        (graphScore c' (d + 1) = graphScore c d ↔
          (c' : ℝ) = (c : ℝ) * (((d : ℝ) + 1) / ((d : ℝ) + 2)) ^ 2)) ∧
      (∀ c c' : ℕ, 1 ≤ c → 1 ≤ c' →
        ((c : ℝ) / 4 < (c' : ℝ) → graphScore c' 1 < graphScore c 0) ∧
        ((c' : ℝ) = (c : ℝ) / 4 → graphScore c' 1 = graphScore c 0) ∧
        ((c' : ℝ) < (c : ℝ) / 4 → graphScore c 0 < graphScore c' 1)) ∧
      graphScore 4 0 = 1 / 4 ∧ graphScore 1 1 = 1 / 4

end WantedExt.Biology.KmerSizeSelectionWanted
