/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Set.Lattice.Bounded

/-!
# Separation algebras
-/

namespace Cslib.SeparationAlgebra

/-- **Separation algebras and their predicate monoids.** A separation algebra is a
cancellative partial commutative monoid on `State`, with partial composition `op` and
unit `u`. Associativity uses `Option.bind` so that either both parenthesized products are
defined and equal or both are undefined. Cancellation compares only defined products.

Two states are separate exactly when their product is defined. A state is a substate of
another exactly when it has a complement whose product is that other state. Predicates are
subsets of `State`; separating conjunction consists of products of separate states satisfying
the respective predicates, and its unit is `{u}`. These operations form a total commutative
monoid ordered by inclusion, and conjunction with a fixed predicate preserves every union,
including the empty union.

Source: C. Calcagno, P. W. O'Hearn and H. Yang, *Local action and abstract separation logic*,
LICS 2007, pp. 366–378, Section 2, Definitions 1 and 2.
<https://doi.org/10.1109/LICS.2007.30> -/
theorem_wanted predicates_commMonoid (State : Type*) (op : State → State → Option State) (u : State)
    (unit : ∀ a : State, op u a = some a)
    (comm : ∀ a b : State, op a b = op b a)
    (assoc : ∀ a b c : State,
      (op a b).bind (fun ab => op ab c) = (op b c).bind (op a))
    (cancel : ∀ a b c d : State, op a b = some d → op a c = some d → b = c) :
    ∃ (separate substate : State → State → Prop) (M : CommMonoid (Set State)),
      (∀ a b : State, separate a b ↔ ∃ c : State, op a b = some c) ∧
      (∀ a c : State, substate a c ↔ ∃ b : State, op a b = some c) ∧
      (∀ (p q : Set State) (c : State), c ∈ M.mul p q ↔
        ∃ a b : State, separate a b ∧ a ∈ p ∧ b ∈ q ∧ op a b = some c) ∧
      M.one = {u} ∧
      @IsOrderedMonoid (Set State) M inferInstance ∧
      (∀ (p : Set State) (S : Set (Set State)),
        M.mul p (⋃₀ S) = ⋃₀ ((M.mul p) '' S))

end Cslib.SeparationAlgebra
