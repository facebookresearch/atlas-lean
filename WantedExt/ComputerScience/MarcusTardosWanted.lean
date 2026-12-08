/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacks
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

namespace MetaMathlibExt

/-- A binary matrix contains the permutation matrix with ones at `(i, π i)` if there
are increasing selected rows with a one in each selected column, whose sequence has
relative order `π`. Both sequences have length `k`, so `ContainsPatternSeq` uses the
whole column sequence. Other entries of the selected submatrix are unrestricted. -/
def ContainsPermutationMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ r c : Fin k → Fin n, StrictMono r ∧
    (∀ i, A (r i) (c i) = true) ∧
    ContainsPatternSeq (List.ofFn fun i => (c i).val) (List.ofFn fun i => (π i).val)

/-- The number of one entries in a square binary matrix. -/
def binaryMatrixOneCount {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun ij => A ij.1 ij.2 = true).card

/-- **Marcus–Tardos theorem (the Füredi–Hajnal conjecture for permutation matrices).**
For every `k × k` permutation matrix, represented by the permutation `π`, there is a
positive integer constant `C`, independent of `n` and `A`, such that every `n × n`
binary matrix avoiding that pattern has at most `C * n` ones. Containment deletes
rows and columns in their original order and requires ones only where the pattern
has ones. An integer constant suffices by rounding up a real constant. The empty
pattern is allowed: every matrix contains it, so its avoidance condition is false.

Source: Adam Marcus and Gábor Tardos, *Excluded Permutation Matrices and the
Stanley–Wilf Conjecture*, Journal of Combinatorial Theory, Series A 107(1)
(2004), 153–160, Theorem 1. -/
theorem_wanted exists_linear_bound_of_avoidsPermutationMatrix (k : ℕ)
    (π : Equiv.Perm (Fin k)) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) Bool),
      ¬ ContainsPermutationMatrix A π → binaryMatrixOneCount A ≤ C * n

end MetaMathlibExt
