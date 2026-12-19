/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AnonymousDisagreementDoseTwins
import Mathlib.Tactic

open Finset

-- Joint tickets for the two binary readings of a pair: before multiplying every
-- individual odds by s, use common-denominator cell weights u, 1, v for zero,
-- one, or two yes replies. These are physically factorizable by the theorem's
-- strict discriminant test. Enumerate all 27 pair-count words; no symmetric-
-- function comparison or root test is used here.
private def u : Fin 3 → ℕ := ![7,10,1]
private def v : Fin 3 → ℕ := ![2,5,11]
private def weight (a b : ℕ) (i j : Fin 3) :=
  if j=0 then u i*b^2 else if j=1 then 15*a*b else v i*a^2
private def count (a b k : ℕ) := ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
  if (if i=1 then 1 else 0)+(if j=1 then 1 else 0)+(if l=1 then 1 else 0)=k then
    weight a b 0 i*weight a b 1 j*weight a b 2 l else 0

example : (∀ k : Fin 4,count 2 1 k=count 1 2 k) ∧
    count 3 1 0*count 1 3 3≠count 1 3 0*count 3 1 3 := by decide
