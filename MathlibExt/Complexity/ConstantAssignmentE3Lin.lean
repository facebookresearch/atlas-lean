/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace MathlibExt.Complexity.ParityConstraints

open Finset
open scoped BigOperators

/-- **Majority right-hand side for three-variable parity equations.** Consider a finite
indexed collection of constraints, each prescribing the XOR of three Boolean variables.
Assign every variable the more frequent right-hand side, choosing true on ties. The number
of equations satisfied is the larger of the two right-hand-side counts and is at least half
of the total. Equations are counted with their multiplicities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Example 7.32, p. 188: choosing the better constant assignment satisfies at
least half of an E3-Lin instance. The exact count with multiplicities, true-on-ties convention
and repeated indices are handled here. -/
theorem constant_assignment_e3lin {I V : Type*} [Fintype I] (scope : I → Fin 3 → V)
    (rhs : I → Bool) :
    let sat := fun (v : V → Bool) i => ((v (scope i 0) ^^ v (scope i 1)) ^^ v (scope i 2)) == rhs i
    let n₀ := (univ.filter (fun i => rhs i = false)).card
    let n₁ := (univ.filter (fun i => rhs i = true)).card
    let b := decide (n₀ ≤ n₁)
    let count := (univ.filter (fun i => sat (fun _ => b) i)).card
    count = max n₀ n₁ ∧ Fintype.card I ≤ 2 * count := by
  intro sat n₀ n₁ b count
  have total : n₀ + n₁ = Fintype.card I := by
    simpa [n₀,n₁,add_comm] using card_filter_add_card_filter_not (s := (univ : Finset I))
      (fun i => rhs i = true)
  have size (c : Bool) : (univ.filter (fun i => sat (fun _ => c) i)).card =
      (univ.filter fun i => rhs i = c).card := by
    congr 1; ext i; cases c <;> cases h : rhs i <;> simp [sat,h]
  change _ = _ ∧ _ ≤ 2 * _
  dsimp only [count]; rw [size]; by_cases h : n₀ ≤ n₁
  · simp only [h,decide_true,max_eq_right h]; change n₁ = n₁ ∧ _; omega
  · simp only [h,decide_false,max_eq_left (le_of_not_ge h)]; change n₀ = n₀ ∧ _; omega

end MathlibExt.Complexity.ParityConstraints
