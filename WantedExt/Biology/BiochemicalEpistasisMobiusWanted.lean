/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Möbius inversion for biochemical epistasis coefficients

For `L` mutations, a genotype is the subset `s` of mutations it carries, and a phenotype `y(s)`
is a real number for each of the `2^L` genotypes (for example `y(s) = -log₁₀ K_{D,s}`). The
biochemical (local) epistasis model of order `K` writes `y(s)` as the sum of coefficients `β_c`
over the subsets `c ⊆ s` with `|c| ≤ K`, that is `interactionValue L K β s` in
`Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis`. At full order `K = L` every `y`
is fit exactly, with unique coefficients given by Möbius inversion over the subset lattice,
`β_c = ∑_{b ⊆ c} (-1)^{|c|-|b|} y(b)`; in particular the pairwise coefficient is
`β_{i,j} = y({i,j}) - y({i}) - y({j}) + y(∅)`. A truncated model of order `K` is exact if and
only if the Möbius coefficients of order greater than `K` vanish.

Source: A. Moulana, T. Dupic, A. M. Phillips et al., "Compensatory epistasis maintains ACE2
affinity in SARS-CoV-2 Omicron BA.1", Nature Communications 13 (2022), Methods "Epistasis
analysis", Eqs. (8)–(9), https://doi.org/10.1038/s41467-022-34506-z.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.Biology.BiochemicalEpistasisMobiusWanted

open Domains.Biology.PopulationGenetics.TruncatedOrderEpistasis

/-- The Möbius-inversion epistasis coefficients of a phenotype `y` on `L` mutations: for each set
`c` of mutations, `β_c = ∑_{b ⊆ c} (-1)^{|c| - |b|} y(b)`, the sum over the powerset of `c`. -/
noncomputable def epistasisCoefficients (L : ℕ) (y : Variant L → ℝ) (c : Variant L) : ℝ :=
  ∑ b ∈ c.powerset, (-1 : ℝ) ^ (c.card - b.card) * y b

/-- **Möbius inversion for biochemical epistasis coefficients** (Moulana et al. 2022, Eqs. (8)–(9)).
Let `L` be the number of mutations and `y : Variant L → ℝ` any phenotype on the `2^L` genotypes
(`Variant L = Finset (Fin L)`, subsets of an `L`-element type, the page's `[L] = {1, …, L}` up to
indexing). With `epistasisCoefficients L y` the Möbius coefficients above and `interactionValue`
the order-`n` sum `∑_{S ⊆ s, |S| ≤ n} β_S` (which includes the empty set, so it is the page's
`β_∅ + ∑_{c ⊆ s, 1 ≤ |c| ≤ K} β_c`):

1. (full-order fit) every `y` is fit exactly at order `L` by its Möbius coefficients;
2. (uniqueness) those coefficients are the unique exact coefficients at order `L`;
3. (pairwise) for distinct `i, j`, `β_{i,j} = y({i,j}) - y({i}) - y({j}) + y(∅)`;
4. (truncation) for `K ≤ L`, some coefficients fit `y` exactly at order `K` iff the Möbius
   coefficients of order greater than `K` vanish (the page states `K < L`; at `K = L` both sides
   hold, the condition being vacuous).

Source: A. Moulana, T. Dupic, A. M. Phillips et al., "Compensatory epistasis maintains ACE2
affinity in SARS-CoV-2 Omicron BA.1", Nature Communications 13 (2022), Methods "Epistasis
analysis", Eqs. (8)–(9), https://doi.org/10.1038/s41467-022-34506-z. -/
theorem_wanted biochemicalEpistasis_mobiusInversion (L : ℕ) (y : Variant L → ℝ) :
  (∀ s, y s = interactionValue L L (epistasisCoefficients L y) s) ∧
  (∀ β : Variant L → ℝ, (∀ s, y s = interactionValue L L β s) → β = epistasisCoefficients L y) ∧
  (∀ i j : Fin L, i ≠ j →
    epistasisCoefficients L y {i, j} = y {i, j} - y {i} - y {j} + y ∅) ∧
  (∀ K : ℕ, K ≤ L →
    ((∃ β : Variant L → ℝ, ∀ s, y s = interactionValue L K β s) ↔
      ∀ c : Variant L, K < c.card → epistasisCoefficients L y c = 0))

end WantedExt.Biology.BiochemicalEpistasisMobiusWanted
