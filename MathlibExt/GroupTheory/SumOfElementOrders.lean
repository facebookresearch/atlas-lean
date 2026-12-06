/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Sums of element orders

For a finite group $G$, the sum of element orders $\psi(G)$ counts the order of every element,
including the identity. We split off the identity's contribution to prove positivity. A trivial
group has sum $1$, and a group of order two has sum $3$.

## References

* Habib Amiri, S. M. Jafarian Amiri and I. M. Isaacs, *Sums of Element Orders in Finite Groups*,
  Communications in Algebra 37 (2009), 2978–2980, introduction, p. 2978.
  https://doi.org/10.1080/00927870802502530
-/

open scoped BigOperators

@[expose] public section

namespace Group

variable (G : Type*) [Group G] [Fintype G]

/-- **Sum of element orders of a finite group.** For a finite group $G$, $\psi(G)$ is the
natural-number sum $\sum_{g\in G} o(g)$, with each element included once. Here $o(g)$ is the least
positive integer $k$ such that $g^k=1$; the identity contributes $1$ by `orderOf_one`. The summands
are the orders themselves, not their Euler totients.

See Amiri, Jafarian Amiri and Isaacs, *Sums of Element Orders in Finite Groups*, introduction,
p. 2978. -/
noncomputable def sumOfElementOrders : ℕ := ∑ g : G, orderOf g

private theorem sum_of_element_orders_eq_sum_erase_add_one [DecidableEq G] :
    sumOfElementOrders G = (∑ g ∈ Finset.univ.erase (1 : G), orderOf g) + 1 := by
  simpa only [sumOfElementOrders, orderOf_one] using
    (Finset.sum_erase_add Finset.univ orderOf (Finset.mem_univ (1 : G))).symm

/-- **Positivity of the sum of element orders.** The sum of element orders of any finite group
is strictly positive. -/
theorem sum_of_element_orders_pos : 0 < sumOfElementOrders G := by
  classical
  rw [sum_of_element_orders_eq_sum_erase_add_one G]
  exact Nat.succ_pos _

/-- **Sum of element orders of the trivial group.** A finite group with a subsingleton carrier
has sum of element orders $1$. -/
theorem sum_of_element_orders_eq_one_of_subsingleton [Subsingleton G] :
    sumOfElementOrders G = 1 := by
  rw [sumOfElementOrders, Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ _), orderOf_one]
  intro g _ hg
  exact (hg (Subsingleton.elim g 1)).elim

/-- **Sum of element orders of a group of order two.** A finite group with exactly two elements
has sum of element orders $3$: the identity contributes $1$ and the other element contributes
$2$. -/
theorem sum_of_element_orders_eq_three_of_card_eq_two (hG : Fintype.card G = 2) :
    sumOfElementOrders G = 3 := by
  classical
  rw [sum_of_element_orders_eq_sum_erase_add_one G]
  have hcard : (Finset.univ.erase (1 : G)).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hG]
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hcard
  have hmem : g ∈ Finset.univ.erase (1 : G) := by
    rw [hg]
    exact Finset.mem_singleton_self g
  have horder : orderOf g = 2 := by
    apply orderOf_eq_prime _ (Finset.mem_erase.mp hmem).1
    rw [← hG]
    exact pow_card_eq_one
  rw [hg, Finset.sum_singleton, horder]

end Group
