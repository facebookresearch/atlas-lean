/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Conditional and marginal independence controls

The three bits have a positive noisy-parity law. Each pair is marginally independent,
but the first and third bits are dependent given the second. Cross-multiplying integer
marginal counts avoids division by the common probability denominator.
-/

namespace MathlibExt.Probability.RecursiveIndependence.Test

private def count3 (x : Fin 3 → Bool) : Nat :=
  let a := if xor (x 0) (x 1) then 15 else 4
  if x 2 then a else 19 - a

-- CI is checked by cross-multiplying integer marginal masses.

private def mass {n : Nat} (w : (Fin n → Bool) → Nat) (S : Finset (Fin n))
    (x : Fin n → Bool) : Nat :=
  ∑ z : Fin n → Bool, if ∀ i ∈ S, z i = x i then w z else 0

private def ci {n : Nat} (w : (Fin n → Bool) → Nat) (A B S : Finset (Fin n)) : Bool :=
  decide (∀ x, mass w (A ∪ B ∪ S) x * mass w S x = mass w (A ∪ S) x * mass w (B ∪ S) x)

example : (∀ x, 0 < count3 x) ∧ (∑ x, count3 x) = 76 := by decide

-- Composition fails for Z versus the joint block (X,Y), even though it is independent
-- of X and of Y separately. The empty-context and nonempty-context decisions go opposite ways.
example : ci count3 {2} {0} ∅ ∧ ci count3 {2} {1} ∅ ∧ ci count3 {0} {1} ∅ ∧
    ¬ ci count3 {2} {0, 1} ∅ ∧ ¬ ci count3 {0} {2} {1} := by decide

-- Both classes have mean zero (the class indexed by `true` takes ±1, the other ±2),
-- but the event `|X| = 1` identifies the class. Equal means do not imply independence.
private def half (z : Fin 4) : Bool := decide (z.val < 2)
private def observation (z : Fin 4) : Int := if half z then (if z = 0 then -1 else 1)
  else if z = 2 then -2 else 2

example : (∑ z : Fin 4, if half z then observation z else 0) = 0 ∧
    (∑ z : Fin 4, if half z then 0 else observation z) = 0 ∧
    (∀ z : Fin 4, half z = true ↔ (observation z).natAbs = 1) ∧
    (Finset.univ.filter (fun z : Fin 4 => half z)).card = 2 := by decide

end MathlibExt.Probability.RecursiveIndependence.Test
