/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Karp.BinPacking
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.BinPackingApproximationWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.BinPacking

/-- **An absolute bin-packing approximation below 3/2 implies P = NP.** If one fixed
polynomial-time algorithm packs every finite list of positive integer item sizes bounded by
a positive capacity into at most `ρ < 3/2` times the optimal number of bins, then `P = NP`.

The algorithm returns the bins themselves; permutation preserves repeated item occurrences.
Comparing with every feasible `K` expresses the purely multiplicative optimal-value bound,
including for the empty list. Polynomial time uses the canonical binary natural-number,
list and product encodings. Both polynomial time and `P = NP` use the canonical multi-stack
machine model of `MetaMathlibExt.ComplexityTheory`.

Sources: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press, 2011; R. M. Karp, "Reducibility among Combinatorial Problems",
in *Complexity of Computer Computations*, Plenum, 1972. -/
theorem_wanted p_eq_np_of_bin_packing_approximation_lt_three_halves
    (ρ : ℝ) (hρ : ρ < 3 / 2)
    (pack : List ℕ × ℕ → List (List ℕ)) (hpoly : IsPolyTime pack)
    (hpacking : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      let bins := pack (items, capacity)
      bins.flatten.Perm items ∧ ∀ bin ∈ bins, bin.sum ≤ capacity)
    (happrox : ∀ (items : List ℕ) (capacity : ℕ),
      0 < capacity → (∀ size ∈ items, 0 < size ∧ size ≤ capacity) →
      ∀ K : ℕ, BinPackingFeasible (items, capacity, K) →
        ((pack (items, capacity)).length : ℝ) ≤ ρ * (K : ℝ)) :
    P = NP

end Cslib.BinPackingApproximationWanted
