/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sorting.ItemSwap

/-!
# Constant item tolls and strict savings from borrowing

Equal positive prices turn weighted sorting back into a minimum-swap-count problem.
For unequal costs the two objectives are different. A five-item instance illustrates
why a solver must consider a helper from outside a nontrivial cycle, even when that
helper starts in the correct position.
-/

public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv Equiv.Perm

/-- **Uniform prices charge exactly twice the common weight per exchange**, including
any redundant exchanges in a competitor script.

Source: exact bill of a constant weight function, proved by list induction. -/
theorem uniform_bill {α : Type*} (u : ℕ) (s : Script α) :
    bill (fun _ => u) s = s.length * (2*u) := by
  induction s with
  | nil => simp [bill]
  | cons e s ih =>
    change u + u + bill (fun _ => u) s = (s.length+1)*(2*u)
    rw [ih,Nat.add_mul]; omega

/-- **Positive uniform weights recover the minimum number of arbitrary exchanges.**
This compares lengths of all scripts with the same effect. It does not concern adjacent
swaps or block transpositions.

Source: specialization of the exact cost optimum here. -/
theorem uniform_shortest {n : ℕ} (u : ℕ) (positive : 0 < u) (p q : Perm (Fin n)) :
    let s := (solve (fun _ => u) p q).2
    replay p s = q ∧ ∀ t, replay p t = q → s.length ≤ t.length := by
  obtain ⟨net,cost,_,best⟩ := solve_spec (fun _ => u) p q
  refine ⟨net,?_⟩; intro t h; have le := best t h
  rw [← cost,uniform_bill,uniform_bill] at le
  exact Nat.le_of_mul_le_mul_right le (by omega)

/-- **Borrowing can strictly beat the internal pivot on the same cycle.** On the four
items of prices 10, 11, 12 and 13, borrowing a distinct item of price 1 costs 61 in five
exchanges, below the internal star's 66 in three. Both scripts have the same permutation
product, so the helper is restored, not consumed by the cheaper solution.

Source: concrete separation proved here by the two pivot identities. -/
theorem borrowing_example :
    let xs : List ℕ := [11,12,13]
    product (borrow 1 10 xs) = product (star 10 xs) ∧
      bill id (borrow 1 10 xs) = 61 ∧ bill id (star 10 xs) = 66 ∧
      (borrow 1 10 xs).length = 5 ∧ (star 10 xs).length = 3 := by
  dsimp only
  have nd : ([10,11,12,13] : List ℕ).Nodup := by decide
  exact ⟨(product_borrow 1 10 _ nd (by decide)).trans (product_star 10 _ nd).symm,rfl,rfl,rfl,rfl⟩

end Cslib.Algorithms.Lean.ItemSwap
