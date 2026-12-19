/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.SeedPermutationHitMoments
public meta import MathlibExt.Complexity.SeedPermutationHitMoments

open PermHits
private def bad (i : Bool) : Finset Bool := {i}
#guard (hits bad (Equiv.refl Bool)).card == 2
#guard (hits bad (Equiv.swap true false)).card == 0
private def crowded (_ : Bool) : Finset Bool := {false}
example : placements crowded 2=0 := by
  have size (p : Equiv.Perm Bool) : (hits crowded p).card≤1 := by
    apply Finset.card_le_one.mpr; intro x xm y ym
    have h (z) (zm : z ∈ hits crowded p) : p z=false := by simpa [hits,crowded] using zm
    exact p.injective ((h _ xm).trans (h _ ym).symm)
  have none (p : Equiv.Perm Bool) : (hits crowded p).card.choose 2=0 :=
    Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le (size p))
  have e := (moment crowded 2).1; simpa [none] using e.symm
