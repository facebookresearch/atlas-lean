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
parsimony labeling of the base tree: the nodes where `c` becomes fixed in all descendants but is
absent in the parent, counting the root as the sole appearance when it already carries `c` (the
roadmap page's convention; the source's edge-based definition does not phrase it this way). Every
character possessed by some taxon has `A c ≥ 1`. The source bounds the minimum number of transfer
edges needed to complete the base tree into a PTN below by `max_c (A c − 1)` and above by
`∑_c (A c − 1)`, so the minimum is approximated within a factor `|C|`, the number of characters
(journal Proposition 12 and Corollary 13; arXiv:2312.02962v1 Proposition 2 and Corollary 1).

This module formalizes only the arithmetic relating those two quantities, over a finite character
index type. It defines `max_c (A c − 1)` and `∑_c (A c − 1)` and proves inequalities between them;
it does not define the network optimum or construct a PTN, and it does not assume `A c ≥ 1` (for an
unmodeled count `A c = 0`, `0 − 1 = 0` by `ℕ` truncation, a totalized convention that does not say
an absent character can be explained). For valid Fitch counts the cited network result places the
optimum between these two quantities, which
turns the second inequality below into the factor-`|C|` approximation guarantee; that reading is an
application of the source, not something proved here.

* `transferLower A = max_c (A c − 1)` and `transferUpper A = ∑_c (A c − 1)`.
* `transferLower_le_transferUpper`: the lower quantity does not exceed the upper quantity.
* `transferUpper_le_card_nsmul_transferLower`: the upper quantity is at most `|C|` times the lower
  quantity, the arithmetic behind the factor-`|C|` approximation.

The tree-based network and labeling structures, the Fitch labeling itself, the characterization of
explaining labelings (preprint Theorem 1), the recognition algorithm (preprint Theorem 2), the
explicit completion achieving the upper bound (preprint Theorem 3 / Algorithm 2), and the relation
to ancestral recombination graphs (preprint Proposition 1) need a development of phylogenetic
networks that this module does not contain; they are left as follow-up work and are not stated
here.

## References

* A. López Sánchez and M. Lafond, "Predicting horizontal gene transfers with perfect transfer
  networks", Algorithms for Molecular Biology 19 (2024) 6 (the bounds are journal Proposition 12 and
  Corollary 13; the same results are arXiv:2312.02962v1 Proposition 2 and Corollary 1).
-/

open scoped BigOperators

namespace Domains.Biology.ComputationalBiology.PerfectTransferNetworks

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The quantity `max_c (A c − 1)`, where `A c` is the first-appearance count of character `c`. For
valid Fitch counts the source identifies it as a lower bound on the number of transfer edges needed
to complete the base tree into a PTN; this module only defines the quantity and relates it to
`transferUpper`. The maximum needs a nonempty index type.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, the
lower bound of journal Proposition 12 (arXiv:2312.02962v1 Proposition 2). -/
def transferLower (A : ι → ℕ) : ℕ := Finset.univ.sup' Finset.univ_nonempty fun c => A c - 1

/-- The quantity `∑_c (A c − 1)`. For valid Fitch counts the source identifies it as an upper bound
on the number of transfer edges needed to complete the base tree into a PTN, one transfer per extra
first appearance; this module only defines the quantity.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, the
upper bound of journal Proposition 12 (arXiv:2312.02962v1 Proposition 2). -/
def transferUpper (A : ι → ℕ) : ℕ := ∑ c, (A c - 1)

/-- **The lower quantity does not exceed the upper quantity.** `max_c (A c − 1) ≤ ∑_c (A c − 1)`;
derived arithmetic, for every `A : ι → ℕ`.

Derived here. For valid Fitch counts it is the consistency of the two bounds of the cited result.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, journal
Proposition 12 (arXiv:2312.02962v1 Proposition 2). -/
theorem transferLower_le_transferUpper (A : ι → ℕ) : transferLower A ≤ transferUpper A := by
  refine Finset.sup'_le _ _ fun c _ => ?_
  exact Finset.single_le_sum (f := fun c => A c - 1) (fun i _ => Nat.zero_le _) (Finset.mem_univ c)

/-- **The factor-`|C|` ratio.** The upper quantity is at most the number of characters times the
lower quantity; derived arithmetic, for every `A : ι → ℕ`. For valid Fitch counts, with the optimum
between the two quantities, this is the source's statement that the minimum number of transfer edges
is approximated within a factor `|C|`.

Derived here. For valid Fitch counts, with the optimum between the two quantities, this is the
source's factor-`|C|` approximation.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, journal
Corollary 13 (arXiv:2312.02962v1 Corollary 1). -/
theorem transferUpper_le_card_nsmul_transferLower (A : ι → ℕ) :
    transferUpper A ≤ Fintype.card ι • transferLower A := by
  rw [transferUpper, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  exact Finset.le_sup' (fun c => A c - 1) (Finset.mem_univ c)

/-- The two quantities agree up to the factor `|C|`: the lower lies below the upper, and the upper
lies below `|C|` times the lower. Derived arithmetic.

Derived here.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, journal
Corollary 13 (arXiv:2312.02962v1 Corollary 1). -/
theorem transferLower_le_and_upper_le_card_nsmul (A : ι → ℕ) :
    transferLower A ≤ transferUpper A ∧ transferUpper A ≤ Fintype.card ι • transferLower A :=
  ⟨transferLower_le_transferUpper A, transferUpper_le_card_nsmul_transferLower A⟩

/-- When every character has a single first appearance (`A c = 1` for all `c`), both quantities are
`0`. For valid Fitch counts the source's existence result then gives a PTN with no transfer edge, so
the optimum is `0`; here only the two quantities are shown to vanish.

Derived here. For valid Fitch counts the zero-transfer conclusion is the existence direction of the
cited result.

Source: A. López Sánchez and M. Lafond, Algorithms for Molecular Biology 19 (2024) 6, journal
Proposition 12 (arXiv:2312.02962v1 Proposition 2). -/
theorem transfer_bounds_eq_zero_of_single {A : ι → ℕ} (h : ∀ c, A c = 1) :
    transferLower A = 0 ∧ transferUpper A = 0 := by
  have hz : ∀ c, A c - 1 = 0 := fun c => by rw [h c]
  constructor
  · simp [transferLower, hz]
  · simp [transferUpper, hz]

end Domains.Biology.ComputationalBiology.PerfectTransferNetworks
