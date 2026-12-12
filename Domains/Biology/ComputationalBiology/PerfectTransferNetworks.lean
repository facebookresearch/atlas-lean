/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Completion bounds for perfect transfer networks

A perfect transfer network (PTN) explains a set of taxa over binary characters by a tree-based
network: a rooted base tree of vertical descent plus horizontal transfer edges, with a labeling in
which each character has a single origin and is never lost along a support edge. López Sánchez and
Lafond (2024) bound the number of transfer edges needed to complete a fixed base tree into a PTN.

For a character `c`, let `A c` be the number of *first-appearance nodes* of `c` in the Fitch
parsimony labeling of the base tree (the nodes where `c` becomes fixed in all descendants but is
absent in the parent). Every character possessed by some taxon has `A c ≥ 1`. Their Theorem 3 and
Corollary 1 bound the minimum number of transfer edges below by `max_c (A c − 1)` and above by
`∑_c (A c − 1)`, so the minimum is approximated within a factor `|C|`, the number of characters.

This module formalizes that counting bound over a finite character index type:

* `transferLower A = max_c (A c − 1)` and `transferUpper A = ∑_c (A c − 1)`.
* `transferLower_le_transferUpper`: the lower bound does not exceed the upper bound.
* `transferUpper_le_card_nsmul_transferLower`: the upper bound is at most `|C|` times the lower
  bound, the factor-`|C|` approximation of Corollary 1.

The tree-based network and labeling structures, the Fitch labeling itself, the characterization of
explaining labelings (Theorem 1), the recognition algorithm (Theorem 2), the explicit completion
achieving the upper bound, and the relation to ancestral recombination graphs (Theorem 4) need a
development of phylogenetic networks that this module does not contain; they are left as follow-up
work and are not stated here.

## References

* A. López Sánchez and M. Lafond, "Predicting horizontal gene transfers with perfect transfer
  networks", Algorithms for Molecular Biology 19 (2024) 6, Theorems 1–3, Propositions 1–2 and
  Corollary 1.
-/

open scoped BigOperators

namespace Domains.Biology.ComputationalBiology.PerfectTransferNetworks

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The lower bound `max_c (A c − 1)` on the number of transfer edges needed to complete the base
tree into a PTN, where `A c` is the number of first-appearance nodes of character `c` in the Fitch
labeling.

Source: A. López Sánchez and M. Lafond, "Predicting horizontal gene transfers with perfect transfer
networks", Algorithms for Molecular Biology 19 (2024) 6, Theorem 3 (the lower bound). -/
def transferLower (A : ι → ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty fun c => A c - 1

/-- The upper bound `∑_c (A c − 1)` on the number of transfer edges needed to complete the base
tree into a PTN; one transfer per extra first appearance suffices.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, Theorem 3
(the upper bound) and Corollary 1. -/
def transferUpper (A : ι → ℕ) : ℕ := ∑ c, (A c - 1)

/-- **The transfer lower bound does not exceed the upper bound.** `max_c (A c − 1) ≤ ∑_c (A c − 1)`.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, Theorem 3. -/
theorem transferLower_le_transferUpper (A : ι → ℕ) : transferLower A ≤ transferUpper A := by
  refine Finset.sup'_le _ _ fun c _ => ?_
  exact Finset.single_le_sum (f := fun c => A c - 1) (fun i _ => Nat.zero_le _) (Finset.mem_univ c)

/-- **The factor-`|C|` approximation.** The upper bound is at most the number of characters times
the lower bound, so the minimum number of transfer edges is approximated within a factor `|C|`.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, Theorem 3 and
Corollary 1. -/
theorem transferUpper_le_card_nsmul_transferLower (A : ι → ℕ) :
    transferUpper A ≤ Fintype.card ι • transferLower A := by
  rw [transferUpper, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  exact Finset.le_sup' (fun c => A c - 1) (Finset.mem_univ c)

/-- The lower bound is sandwiched below the upper bound and above `(1/|C|)` of it: both bounds are
the same up to the factor `|C|`.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6,
Corollary 1. -/
theorem transferLower_le_and_upper_le_card_nsmul (A : ι → ℕ) :
    transferLower A ≤ transferUpper A ∧ transferUpper A ≤ Fintype.card ι • transferLower A :=
  ⟨transferLower_le_transferUpper A, transferUpper_le_card_nsmul_transferLower A⟩

/-- When every character has a single first appearance (`A c = 1` for all `c`), no transfer edge is
needed: the base tree is already a PTN, and both bounds are `0`.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, Theorem 3. -/
theorem transfer_bounds_eq_zero_of_single {A : ι → ℕ} (h : ∀ c, A c = 1) :
    transferLower A = 0 ∧ transferUpper A = 0 := by
  have hz : ∀ c, A c - 1 = 0 := fun c => by rw [h c]
  constructor
  · simp [transferLower, hz]
  · simp [transferUpper, hz]

end Domains.Biology.ComputationalBiology.PerfectTransferNetworks
