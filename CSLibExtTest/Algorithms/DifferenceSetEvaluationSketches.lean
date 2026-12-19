/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.DifferenceSetEvaluationSketches
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Directed reconciliation and its site-count/denominator boundaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Lemma 2.4, p. 14, and Construction 5.14 / Proposition 5.15, pp. 139–140.
These small exact reconciliation examples are supplied here, not examples from the book.
-/

open DifferenceSetEvaluationSketches Finset
local notation "K" => ZMod 7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Two candidates of imbalance zero and total size two. At the legal site zero, their nonzero
-- ratios agree: 2/1 = 4/2. Adding the legal site 3 separates them. No key is a site.
example : let P : Finset K × Finset K := ({2}, {1})
    let Q : Finset K × Finset K := ({4}, {2})
    P ≠ Q ∧ fits {0} (fun _ => 2) 2 0 P ∧ fits {0} (fun _ => 2) 2 0 Q ∧
    symbol P.1 3 / symbol P.2 3 ≠ symbol Q.1 3 / symbol Q.2 3 := by decide +kernel

-- Sender and receiver share key 5, which is not even in the search universe. The two actual
-- quotients suffice to recover the ORDERED differences, and reversing the roles exchanges them.
private def A : Finset K := {2, 5}
private def B : Finset K := {1, 5}
example : decode [1, 2, 4] {0, 3} (fun t => symbol A t / symbol B t) 2 0 = some ({2}, {1}) ∧
    decode [1, 2, 4] {0, 3} (fun t => symbol B t / symbol A t) 2 0 = some ({1}, {2}) :=
  by decide +kernel

-- At their shared key the raw ratio is Lean's totalized 0/0, not the reduced ratio. At a
-- numerator-only key 2 the raw zero is valid and the reduced ratio is also zero.
example : symbol A 5 / symbol B 5 = 0 ∧ symbol ({2} : Finset K) 5 / symbol ({1} : Finset K) 5 ≠ 0 ∧
    symbol A 2 / symbol B 2 = 0 ∧ symbol ({2} : Finset K) 2 / symbol ({1} : Finset K) 2 = 0 :=
  by decide +kernel

-- Zero difference budget takes no measurements. An incompatible nonzero imbalance cannot fit it.
example : decode ([] : List K) ∅ (fun _ => 3) 0 0 = some (∅, ∅) ∧
    decode ([] : List K) ∅ (fun _ => 3) 0 1 = none := by decide +kernel

-- The promised signed difference matters even with d sites. These two legal singleton changes
-- (one insertion versus one deletion) agree at t=0 modulo 7 but have opposite imbalances.
example : fits ({0} : Finset K) (fun _ => 5) 1 1 ({2}, ∅) ∧
    fits ({0} : Finset K) (fun _ => 5) 1 (-1) (∅, {4}) := by decide +kernel

-- Receiver has key 5 already. Only the two actual transmitted symbols matter, and the list
-- of possible changes need not contain 5.
example : reconcile B {0, 3} [1, 2, 4] (fun t => if t = 0 then 3 else if t = 3 then 5 else 0)
    2 2 = some A := by decide +kernel
