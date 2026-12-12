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
# Rent division, envy-free solutions and maximin solutions

Housemates share a house with as many rooms as housemates and divide the rent. A rent division
instance (`Instance n`) has `n` players and `n` rooms, both indexed by `Fin n`, a total rent
`R ≥ 0` and values `v i j ≥ 0` of player `i` for room `j`, with `∑ j, v i j = R` for every player.
A solution (`Instance.Solution`) assigns the rooms to the players by a bijection `σ` and prices the
rooms with real numbers `p j`, of any sign, that sum to the rent. Player `i`'s utility for room `j`
at the price `p j` is `v i j - p j` (`Instance.utility`). A solution is envy-free when every player
likes their own room at its price at least as much as any other room at its price
(`Instance.Solution.IsEnvyFree`), and it is a maximin solution when it is envy-free and maximizes
the smallest utility of a player among all envy-free solutions
(`Instance.Solution.IsMaximin`).

## Main definitions

* `Instance`: a rent division instance.
* `Instance.Solution`: an assignment of the rooms with prices that sum to the rent.
* `Instance.utility`: a player's utility for a room at given prices.
* `Instance.Solution.IsEnvyFree`: envy-free solutions.
* `Instance.Solution.IsMaximin`: maximin solutions.

## Implementation notes

The players and the rooms are both indexed by `Fin n`, so an assignment is a permutation of
`Fin n`. The smallest utility of a player is the infimum of the players' utilities, which for
`n ≥ 1` is their minimum; for `n = 0` it is read as `0`, which is the same for every solution.

The source read is the extended abstract of Gal, Mash, Procaccia and Zick at IJCAI 2017. Its
Section 1 takes each player's values for the rooms to sum up to the total rent, defines the
utility `v i j - p j`, a solution as an assignment of the rooms and a division of the rent, and
envy-freeness, and it considers maximizing the minimum utility of any player subject to
envy-freeness; Section 2 calls this the maximin solution, crediting it to Alkan, Demange and Gale;
and footnote 3 says that prices are unconstrained throughout. It does not state the nonnegativity
of the rent and of the values, which `Instance` assumes.

## References

* Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, "Which is the fairest (rent division) of them
  all?", Journal of the ACM 64(6) (2017), Article 39, doi:10.1145/3131361; extended abstract in
  Proceedings of the 26th International Joint Conference on Artificial Intelligence (IJCAI 2017),
  4841–4843 (the version read): Sections 1 and 2 and footnote 3.
* A. Alkan, G. Demange and D. Gale, "Fair allocation of indivisible goods and criteria of
  justice", Econometrica 59(4) (1991), 1023–1039.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.RentDivision

open Finset

/-- **Rent division instance.** A rent division instance has `n` players and `n` rooms, both
indexed by `Fin n`, a total rent `R ≥ 0`, and values `v i j ≥ 0` of player `i` for room `j` such
that `∑ j, v i j = R` for every player `i`.

Source: introduced here, for the rent division instances of Y. Gal, M. Mash, A. D. Procaccia and
Y. Zick (Journal of the ACM 64(6) (2017), Article 39; numbering of the IJCAI 2017 extended abstract,
the version read: Section 1), which are stated there for values of each player for the rooms that
sum up to the total rent. -/
structure Instance (n : ℕ) where
  /-- The total rent `R`. -/
  rent : ℝ
  /-- The value `v i j` of player `i` for room `j`. -/
  value : Fin n → Fin n → ℝ
  /-- The total rent is nonnegative. -/
  rent_nonneg : 0 ≤ rent
  /-- Every value is nonnegative. -/
  value_nonneg : ∀ i j, 0 ≤ value i j
  /-- Every player's values for the rooms sum to the total rent. -/
  sum_value : ∀ i, ∑ j, value i j = rent

namespace Instance

variable {n : ℕ} (I : Instance n)

/-- **Rent division solution.** A solution of the rent division instance `I` with total rent `R`
is a bijection `σ` from the players to the rooms, player `i` getting room `σ i`, together with
prices `p j ∈ ℝ` of the rooms, possibly negative, such that `∑ j, p j = R`.

Source: Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, Journal of the ACM 64(6) (2017),
Article 39; numbering of the IJCAI 2017 extended abstract (the version read): Section 1 and
footnote 3. -/
structure Solution where
  /-- The assignment `σ`: player `i` gets room `σ i`. -/
  assign : Fin n ≃ Fin n
  /-- The price `p j` of room `j`. -/
  price : Fin n → ℝ
  /-- The prices sum to the total rent. -/
  sum_price : ∑ j, price j = I.rent

/-- **Utility in rent division.** For the rent division instance `I` with values `v i j` and prices
`p` of the rooms, the utility of player `i` for room `j` at the price `p j` is `v i j - p j`.

Source: Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, Journal of the ACM 64(6) (2017),
Article 39; numbering of the IJCAI 2017 extended abstract (the version read): Section 1. -/
def utility (p : Fin n → ℝ) (i j : Fin n) : ℝ :=
  I.value i j - p j

namespace Solution

variable {I}

/-- **Envy-free rent division.** A solution `(σ, p)` of the rent division instance `I` with
values `v i j` is envy-free when `v i (σ i) - p (σ i) ≥ v i j - p j` for every player `i` and every
room `j`: each player's utility for their own room at its price is at least their utility for any
other room at its price.

Source: Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, Journal of the ACM 64(6) (2017),
Article 39; numbering of the IJCAI 2017 extended abstract (the version read): Section 1. -/
def IsEnvyFree (s : I.Solution) : Prop :=
  ∀ i j, I.utility s.price i j ≤ I.utility s.price i (s.assign i)

/-- **Maximin rent division.** A solution `(σ, p)` of the rent division instance `I` with values
`v i j` is a maximin solution when it is envy-free and maximizes `min_i (v i (σ i) - p (σ i))`, the
smallest utility of a player for their own room, among all envy-free solutions: for every
envy-free solution `(τ, q)`, `min_i (v i (τ i) - q (τ i)) ≤ min_i (v i (σ i) - p (σ i))`, with the
minimum over no players read as `0`.

Source: Y. Gal, M. Mash, A. D. Procaccia and Y. Zick, Journal of the ACM 64(6) (2017),
Article 39; numbering of the IJCAI 2017 extended abstract (the version read): Sections 1 and 2;
Section 2 credits the maximin solution to A. Alkan, G. Demange and D. Gale, Econometrica 59(4)
(1991), 1023–1039. -/
def IsMaximin (s : I.Solution) : Prop :=
  s.IsEnvyFree ∧ ∀ t : I.Solution, t.IsEnvyFree →
    ⨅ i, I.utility t.price i (t.assign i) ≤ ⨅ i, I.utility s.price i (s.assign i)

end Solution

end Instance

end MathlibExt.GameTheory.FairDivision.RentDivision
