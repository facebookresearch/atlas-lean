/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs

/-!
# Fair division with money: utilitarian assignments and envy-free contributions

Players `1, …, n`, with `n ≥ 1`, share a finite set `K` of objects and a total cost `C`. An
assignment (`Assignment`) gives player `i` a bundle `B i ⊆ K`, the bundles being pairwise disjoint
with union `K`; a problem (`Problem`) fixes a nonempty set of admissible assignments, closed under
permuting the bundles among the players, the players' bids `b i : 2 ^ K → ℝ` for bundles, and the
cost `C`. Contributions (`Problem.Contributions`) split the cost among the players, and player `i`'s
utility from a bundle `B` at the price `c` is `b i B - c` (`Problem.utility`). An admissible
assignment is utilitarian (`Problem.IsUtilitarian`) when it maximizes the sum of the bids for the
players' bundles; contributions for an assignment are envy-free (`Problem.IsEnvyFree`) when no
player prefers another player's bundle at its contribution to her own; and an assignment satisfies
the qualification condition (`Problem.SatisfiesQualification`) when each player's bids for all
its bundles add up to at least the cost.

## Main definitions

* `Assignment`: tuples of pairwise disjoint bundles covering the objects.
* `Problem`: a fair-division problem with money.
* `Problem.Contributions`: contributions that sum to the cost.
* `Problem.utility`: the quasi-linear utility.
* `Problem.IsUtilitarian`: utilitarian assignments.
* `Problem.IsEnvyFree`: envy-free contributions for an assignment.
* `Problem.SatisfiesQualification`: the qualification condition.

## Implementation notes

The players are indexed by `Fin n` and the subsets of `K` are `Set K`. Closure of the admissible
assignments under permuting the bundles is stated for assignments: for an admissible assignment
`B` and a permutation `π` of the players, every assignment whose bundle of player `i` is
`B (π i)` is admissible.

In the source, Section 2 characterizes the possible assignments as the tuples of pairwise
disjoint bundles with union `K` satisfying additional restrictions on the bundles, which may be
any restrictions that are player-anonymous (p. 727); `Problem` takes this as a nonempty set of
assignments closed under permuting the bundles. The source states envy-freeness for a utilitarian
allocation and its Assumption 3, which it calls an individual qualification constraint, for a
utilitarian assignment (p. 728); `Problem.IsEnvyFree` and `Problem.SatisfiesQualification` are
defined for every assignment.

## References

* C.-J. Haake, M. G. Raith and F. E. Su, "Bidding for envy-freeness: A procedural approach to
  n-player fair-division problems", Social Choice and Welfare 19 (2002), 723–749,
  doi:10.1007/s003550100149, Section 2 (pp. 726–728).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney

open Finset

/-- **Assignment of objects to players.** An assignment of a set `K` of objects to the players
`1, …, n`, indexed by `Fin n`, is a tuple `(B 1, …, B n)` of pairwise disjoint subsets of `K`
whose union is `K`; bundles may be empty.

Source: based on C.-J. Haake, M. G. Raith and F. E. Su, Social Choice and Welfare 19 (2002),
723–749, Section 2, pp. 726–727. The paper uses a finite set of objects and a nonempty group
of players; this standalone definition allows any object type and any natural number of players. -/
structure Assignment (n : ℕ) (K : Type*) where
  /-- The bundle `B i` of player `i`. -/
  bundle : Fin n → Set K
  /-- The bundles of different players are disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (bundle i) (bundle j)
  /-- The bundles cover all the objects. -/
  iUnion_bundle : ⋃ i, bundle i = Set.univ

/-- **Fair-division problem with money.** A fair-division problem with money has `n ≥ 1` players
`1, …, n`, indexed by `Fin n`, a finite set `K` of objects, a nonempty set `𝔅` of admissible
assignments of `K` to the players that is closed under permuting the bundles among the players
(if `B ∈ 𝔅` and `π` is a permutation of the players, then the assignment whose bundle of player
`i` is `B (π i)` is in `𝔅`), a bid function `b i : 2 ^ K → ℝ` for each player `i`, and a total
cost `C ∈ ℝ`.

Source: introduced here, for the fair-division problems of C.-J. Haake, M. G. Raith and F. E. Su
(Social Choice and Welfare 19 (2002), 723–749, Section 2, pp. 726–727), which are stated there for
a set of assignments with additional restrictions on the bundles that are player-anonymous. -/
structure Problem (n : ℕ) (K : Type*) where
  /-- There is at least one player. -/
  one_le : 1 ≤ n
  /-- The set of objects is finite. -/
  finite_objects : Finite K
  /-- The admissible assignments `𝔅`. -/
  admissible : Set (Assignment n K)
  /-- Some assignment is admissible. -/
  admissible_nonempty : admissible.Nonempty
  /-- Permuting the bundles of an admissible assignment among the players gives an admissible
  assignment. -/
  perm_mem : ∀ B ∈ admissible, ∀ π : Equiv.Perm (Fin n), ∀ B' : Assignment n K,
    (∀ i, B'.bundle i = B.bundle (π i)) → B' ∈ admissible
  /-- The bid `b i S` of player `i` for the bundle `S`. -/
  bid : Fin n → Set K → ℝ
  /-- The total cost `C`. -/
  cost : ℝ

namespace Problem

variable {n : ℕ} {K : Type*} (P : Problem n K)

/-- **Contributions to the cost.** Contributions for the fair-division problem `P` with total cost
`C` are real numbers `c 1, …, c n`, one for each player, with `∑ i, c i = C`.

Source: C.-J. Haake, M. G. Raith and F. E. Su, Social Choice and Welfare 19 (2002), 723–749,
Section 2, p. 727. -/
structure Contributions where
  /-- The contribution `c i` of player `i`. -/
  amount : Fin n → ℝ
  /-- The contributions sum to the total cost. -/
  sum_amount : ∑ i, amount i = P.cost

/-- **Quasi-linear utility.** In the fair-division problem `P` with bids `b i`, player `i`'s utility
from the bundle `S` at the price `c` is `u i (S, c) = b i S - c`.

Source: C.-J. Haake, M. G. Raith and F. E. Su, Social Choice and Welfare 19 (2002), 723–749,
Section 2, Assumption 2, p. 727. -/
def utility (i : Fin n) (S : Set K) (c : ℝ) : ℝ :=
  P.bid i S - c

/-- **Utilitarian assignment.** An assignment `B` is utilitarian for the fair-division problem `P`
with admissible assignments `𝔅` and bids `b i` when `B ∈ 𝔅` and `B` maximizes `∑ i, b i (B i)`
over `𝔅`: `∑ i, b i (B' i) ≤ ∑ i, b i (B i)` for every `B' ∈ 𝔅`.

Source: C.-J. Haake, M. G. Raith and F. E. Su, Social Choice and Welfare 19 (2002), 723–749,
Section 2, p. 727. -/
def IsUtilitarian (B : Assignment n K) : Prop :=
  B ∈ P.admissible ∧
    ∀ B' ∈ P.admissible, ∑ i, P.bid i (B'.bundle i) ≤ ∑ i, P.bid i (B.bundle i)

/-- **Envy-free contributions.** Contributions `c` for an assignment `B` in the fair-division
problem `P` are envy-free when `u i (B j, c j) ≤ u i (B i, c i)` for all players `i` and `j`: no
player prefers another player's bundle at its contribution to her own bundle at hers.

Source: introduced here, for the envy-freeness of C.-J. Haake, M. G. Raith and F. E. Su (Social
Choice and Welfare 19 (2002), 723–749, Section 2, p. 728), which is stated there for a utilitarian
allocation. -/
def IsEnvyFree (B : Assignment n K) (c : P.Contributions) : Prop :=
  ∀ i j, P.utility i (B.bundle j) (c.amount j) ≤ P.utility i (B.bundle i) (c.amount i)

/-- **Qualification condition.** An assignment `B` satisfies the qualification condition for the
fair-division problem `P` with bids `b i` and total cost `C` when `C ≤ ∑ j, b i (B j)` for every
player `i`: each player's bids for all the bundles of `B` add up to at least the cost.

Source: introduced here, for the individual qualification constraint of C.-J. Haake, M. G. Raith
and F. E. Su (Social Choice and Welfare 19 (2002), 723–749, Section 2, Assumption 3, p. 728),
which is stated there for a utilitarian assignment. -/
def SatisfiesQualification (B : Assignment n K) : Prop :=
  ∀ i, P.cost ≤ ∑ j, P.bid i (B.bundle j)

end Problem

end MathlibExt.GameTheory.FairDivision.FairDivisionWithMoney
