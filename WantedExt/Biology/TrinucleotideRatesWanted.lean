/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace WantedExt.Biology.TrinucleotideRatesWanted

open Finset Matrix

/-- The context-dependent substitution and gap model estimated from a close outgroup.
A state `a : Fin 3 → Fin 4` records the left neighbour, focal nucleotide and right neighbour
at indices `0`, `1`, `2`, with nucleotides ordered `A`, `C`, `G`, `T`: there are `64` states.
The inputs are corrected focal-lineage substitution probabilities `p a b`, the ancestral-base
count `Na`, and observed insertion and deletion counts `ins k`, `del k` by event size.

The generator uses only off-diagonal entries of `p`, has diagonal entries equal to the negative
sum of the other entries in their row, and has zero row sums. No symmetry hypothesis is imposed.
Its transition function is the matrix exponential at branch length `t`, measured in units of
the focal lineage. The insertion and overlapping-deletion functions record the first-order
values for a window of `n` positions. The overlap factor is computed in natural numbers before
casting to reals, so it is zero when `k = n = 0`; division by zero gives zero when `Na = 0`.
These algebraic formulas are totalized for all real inputs and times; no assertion that the
first-order indel values always belong to `[0, 1]` is made.

Source: S. Asthana, M. Roytberg, J. Stamatoyannopoulos and S. Sunyaev,
"Analysis of sequence conservation at nucleotide resolution", PLoS Computational Biology
3 (2007), e254, Methods ("Estimation of mutation rates", "Gap model"),
https://doi.org/10.1371/journal.pcbi.0030254. -/
public theorem_wanted closeOutgroupModel_exists
    (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (Na : ℕ) (ins del : ℕ → ℕ) :
    Fintype.card (Fin 3 → Fin 4) = 64 ∧
    ∃ Q : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ,
    ∃ P : ℝ → Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ,
    ∃ insertion deletion : ℝ → ℕ → ℕ → ℝ,
      (∀ a b, Q a b = if a = b then -∑ c ∈ univ.erase a, p a c else p a b) ∧
      (∀ a, Q a a = -∑ b ∈ univ.erase a, Q a b) ∧
      (∀ a, ∑ b, Q a b = 0) ∧
      (∀ t, P t = NormedSpace.exp (t • Q)) ∧
      (∀ t k n, insertion t k n = t * ((ins k : ℝ) * n / Na)) ∧
      (∀ t k n, deletion t k n = t * (((k + n - 1 : ℕ) : ℝ) * del k / Na)) ∧
      (∀ t, deletion t 0 0 = 0) ∧
      (Na = 0 → ∀ t k n, insertion t k n = 0 ∧ deletion t k n = 0)

end WantedExt.Biology.TrinucleotideRatesWanted
