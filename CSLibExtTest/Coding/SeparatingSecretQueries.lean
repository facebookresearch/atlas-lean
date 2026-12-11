/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.SeparatingSecretQueries
meta import CSLibExt.Coding.SeparatingSecretQueries

/-! # A switching transcript whose first anchor fails

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.7(2), p. 163; these small cases exercise the tagged query and constraint construction given here, not an example from the book.
-/

open Cslib.CodingTheory.SecretQueries Cslib.Algorithms.SAT.TwoSAT
private def x (_ : Fin 2) := false
private def y (i : Fin 2) := decide (i = 1)
private def replies (i : Fin 2) (u v : Tag 2) := ask i u v x && ask i u v y

-- Answer false whenever possible. Both words agree at bit zero, and opposite negative
-- unit constraints there exclude both settings of one variable. The second anchor works.
example : Fits replies x y := by
  intro i u v; unfold replies; cases ask i u v x <;> cases ask i u v y <;> decide
#guard !decide2SAT (constraints replies 0) && decide2SAT (constraints replies 1)
#guard let z := decode replies; z.1 == {x, y} && z.2 == 6
#guard (constraints replies 1).length == 48 && (recover replies 1).2 == (4, 52)

-- The diagonal and off-diagonal pairs have identical coordinate marginals. This tagged
-- question asks whether the two bits agree, so its answers separate the pairs exactly.
example : let u : Tag 2 := (false, 1, false); let v : Tag 2 := (true, 1, true)
    ask 0 u v x = true ∧ ask 0 u v (fun _ ↦ true) = true ∧
    ask 0 u v y = false ∧ ask 0 u v (fun j ↦ !y j) = false := by decide

-- No question exists for an empty word. Repeated nonempty secrets also give a valid list.
#guard let z := decode (n := 0) (fun _ _ _ ↦ false); z.1.card == 1 && z.2 == 0
#guard let z := decode (fun i u v ↦ ask i u v y); decide (y ∈ z.1) && z.1.card ≤ 2
