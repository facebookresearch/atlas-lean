/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Monotone.Basic

/-! # Widening and narrowing operators on partial orders -/

public section

namespace Cslib.AbstractInterpretation

/-- A **widening** on a partial order is a binary operation `widen` satisfying two conditions.
First, `widen a b` is an upper bound of `a` and `b` for all inputs. Second, for every monotone
sequence `x : ℕ → A`, the iterates `y 0 = x 0`, `y (n + 1) = widen (y n) (x (n + 1))` do not
increase strictly at every step. This implies eventual stabilisation for monotone inputs:
infinitely many strict increases would still form an admissible run after omitting the inputs
at steps that leave `y` unchanged. A single plateau need not be permanent. No lattice operations
are assumed, and no stabilisation claim is made for inputs outside the monotonicity hypothesis.

Source: P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation*, PLILP 1992, §4, conditions (6)–(8). -/
structure IsWidening {A : Type*} [PartialOrder A] (widen : A → A → A) : Prop where
  left_le : ∀ a b, a ≤ widen a b
  right_le : ∀ a b, b ≤ widen a b
  not_stepwise_strict : ∀ (x y : ℕ → A), Monotone x → y 0 = x 0 →
    (∀ n, y (n + 1) = widen (y n) (x (n + 1))) → ¬ (∀ n, y n < y (n + 1))

/-- A **narrowing** on a partial order is a binary operation `narrow` such that
`b ≤ narrow a b ≤ a` whenever `b ≤ a`. For every antitone sequence `x : ℕ → A`, the iterates
`y 0 = x 0`, `y (n + 1) = narrow (y n) (x (n + 1))` do not decrease strictly at every step.
The bounds keep `x n ≤ y n` and make `y` antitone. Thus the chain law implies eventual
stabilisation for antitone inputs: infinitely many strict decreases would still form an
admissible run after omitting the inputs at steps that leave `y` unchanged. A single plateau
need not be permanent. The interval bounds apply only when `b ≤ a`; no lattice operations
are assumed, and no stabilisation claim is made for inputs outside the antitonicity hypothesis.

Source: P. Cousot and R. Cousot, *Comparing the Galois Connection and Widening/Narrowing
Approaches to Abstract Interpretation*, PLILP 1992, §4, conditions (10)–(11). -/
structure IsNarrowing {A : Type*} [PartialOrder A] (narrow : A → A → A) : Prop where
  between : ∀ a b, b ≤ a → b ≤ narrow a b ∧ narrow a b ≤ a
  not_stepwise_strict : ∀ (x y : ℕ → A), Antitone x → y 0 = x 0 →
    (∀ n, y (n + 1) = narrow (y n) (x (n + 1))) → ¬ (∀ n, y (n + 1) < y n)

end Cslib.AbstractInterpretation
