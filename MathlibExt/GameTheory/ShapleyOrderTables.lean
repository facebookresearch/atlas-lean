/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ShapleyRandomOrder
import Mathlib.Algebra.BigOperators.Field

/-! # Marginal vectors of unnormalized tables and the order-count identity

`marginalVector` is defined for normalized games, with `v(∅) = 0`. Marginal contributions make
sense for any table `w` of coalition worths. Along any order they telescope to `w(N) - w(∅)`
rather than to `w(N)`, and adding one constant to every entry, the empty coalition included,
changes no marginal contribution. Normalizing a table by subtracting `w(∅)` therefore gives a
game with the same marginal vectors.

Counting orders by the predecessors of a fixed player gives the identity
`∑_{S ⊆ N \ {i}} |S|! (n - 1 - |S|)! = n!`, so the weights `|S|! (n - 1 - |S|)! / n!` of the
subset formula add up to `1`.

## Main definitions

* `tableMarginalVector w e`: the marginal contributions `w(P ∪ {i}) - w(P)` along the order `e`
  for an arbitrary table `w`.
* `normalizeTable w`: the game `S ↦ w(S) - w(∅)`.

## Main results

* `sum_tableMarginalVector_orderPrefix`, `sum_tableMarginalVector`: along any prefix and in
  total, the marginal contributions add up to `w(A) - w(∅)` and `w(N) - w(∅)`.
* `tableMarginalVector_add_const`: a constant shift of the whole table leaves every marginal
  vector unchanged.
* `sum_factorial_mul_factorial`, `sum_factorial_mul_factorial_div`: the order counts over the
  coalitions not containing a player add up to `n!`, and their frequencies to `1`.

## References

* Martin J. Osborne and Ariel Rubinstein, *A Course in Game Theory*, MIT Press (1994),
  Definition 291.2 and p. 291 (orders of arrival and marginal contributions).
* Kamal Jain and Mohammad Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
  University Press, 2007, pp. 385–410, §15.6.1, p. 403 (incremental cost sharing and the
  probability `s! (n - 1 - s)! / n!`).
-/

namespace MathlibExt.GameTheory.ShapleyValue

open Finset

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- **Marginal vector of a table.** For an arbitrary table `w` of coalition worths, with
`w(∅)` possibly nonzero, and an order `e`, each player `i` receives `w(P ∪ {i}) - w(P)` on
joining its predecessors `P`. For a game this is `marginalVector`
(`marginalVector_eq_tableMarginalVector`). -/
@[expose] public noncomputable def tableMarginalVector (w : Set Player → ℝ)
    (e : Fin (Fintype.card Player) ≃ Player) (i : Player) : ℝ :=
  w ↑(insert i (predecessors e i)) - w ↑(predecessors e i)

/-- The marginal vector of a game is the marginal vector of its worth table. -/
public theorem marginalVector_eq_tableMarginalVector (v : CoopGame Player)
    (e : Fin (Fintype.card Player) ≃ Player) :
    marginalVector v e = tableMarginalVector v.charFun e :=
  rfl

/-- **Normalization of a table.** Subtracting `w(∅)` from every entry of a table gives a game. -/
@[expose] public def normalizeTable (w : Set Player → ℝ) : CoopGame Player where
  charFun S := w S - w ∅
  empty := sub_self _

/-- **Constant shifts do not change marginal vectors.** Adding the same constant `c` to every
entry of a table, the empty coalition included, leaves every marginal contribution in every
order unchanged. -/
public theorem tableMarginalVector_add_const (w : Set Player → ℝ) (c : ℝ)
    (e : Fin (Fintype.card Player) ≃ Player) :
    tableMarginalVector (fun S => w S + c) e = tableMarginalVector w e := by
  funext i
  simp only [tableMarginalVector]
  ring

/-- A table and its normalization have the same marginal vectors. -/
public theorem tableMarginalVector_eq_marginalVector_normalizeTable (w : Set Player → ℝ)
    (e : Fin (Fintype.card Player) ≃ Player) :
    tableMarginalVector w e = marginalVector (normalizeTable w) e := by
  rw [marginalVector_eq_tableMarginalVector]
  exact (tableMarginalVector_add_const w (-w ∅) e).symm

/-- **Telescoping along a prefix for a table.** For every table `w`, order `e` and `k ≤ n`, the
marginal contributions of the first `k` players add up to `w(A_k) - w(∅)`, where `A_k` is the
coalition they form. -/
public theorem sum_tableMarginalVector_orderPrefix (w : Set Player → ℝ)
    (e : Fin (Fintype.card Player) ≃ Player) {k : ℕ} (hk : k ≤ Fintype.card Player) :
    ∑ i ∈ orderPrefix e k, tableMarginalVector w e i = w ↑(orderPrefix e k) - w ∅ := by
  rw [tableMarginalVector_eq_marginalVector_normalizeTable,
    sum_marginalVector_orderPrefix _ e hk]
  rfl

/-- **The marginal payments of a table sum to `w(N) - w(∅)`.** For a table with
`w(∅) = c`, possibly nonzero, the marginal payments of every order add up to `w(N) - c`, also
when there are no players. -/
public theorem sum_tableMarginalVector (w : Set Player → ℝ)
    (e : Fin (Fintype.card Player) ≃ Player) :
    ∑ i, tableMarginalVector w e i = w Set.univ - w ∅ := by
  rw [tableMarginalVector_eq_marginalVector_normalizeTable, sum_marginalVector]
  rfl

/-- **Orders counted by predecessor coalitions.** For each player `i`, the counts
`|S|! (n - 1 - |S|)!` of the orders giving `i` the predecessors `S`, summed over the coalitions
`S` not containing `i`, give the number `n!` of all orders. -/
public theorem sum_factorial_mul_factorial (i : Player) :
    ∑ S ∈ (univ.erase i).powerset,
      S.card.factorial * (Fintype.card Player - 1 - S.card).factorial =
        (Fintype.card Player).factorial := by
  have hmaps : ∀ e ∈ (univ : Finset (Fin (Fintype.card Player) ≃ Player)),
      predecessors e i ∈ (univ.erase i).powerset := by
    intro e _
    rw [mem_powerset]
    intro j hj
    exact mem_erase.mpr ⟨fun h => notMem_predecessors_self e i (h ▸ hj), mem_univ j⟩
  have htotal : (univ : Finset (Fin (Fintype.card Player) ≃ Player)).card =
      (Fintype.card Player).factorial := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)),
      Fintype.card_fin]
  rw [← htotal, card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => (notMem_erase i univ) (mem_powerset.mp hS h)
  rw [← card_orders_predecessors_eq i S hi, Fintype.card_subtype]

/-- **The subset-formula weights add up to one.** For each player `i`,
`∑_{S ⊆ N \ {i}} |S|! (n - 1 - |S|)! / n! = 1`: the frequencies of the predecessor coalitions of
`i` over all orders form a probability distribution. -/
public theorem sum_factorial_mul_factorial_div (i : Player) :
    ∑ S ∈ (univ.erase i).powerset,
      (S.card.factorial * (Fintype.card Player - 1 - S.card).factorial : ℝ) /
        (Fintype.card Player).factorial = 1 := by
  have hfac : ((Fintype.card Player).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← sum_div, div_eq_one_iff_eq hfac]
  exact_mod_cast sum_factorial_mul_factorial i

end MathlibExt.GameTheory.ShapleyValue
