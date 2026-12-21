/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

/-! # The first seven terms of two Euclid–Mullin sequences -/

namespace MetaMathlibExt
open Finset

private def lo : Fin 7 → ℕ := ![2,3,7,43,13,53,5]
private def hi : Fin 7 → ℕ := ![2,3,7,43,139,50207,340999]
private def start (s : Fin 7 → ℕ) (i : Fin 6) := (∏ j : Fin (i.val+1), s ⟨j.val,by omega⟩)+1

/-- **The least- and greatest-prime-factor Euclid–Mullin sequences diverge after 43.**
Start both sequences at $2$. At each step form $1$ plus the product of the terms so far, and
take as the next term its least prime factor in one sequence and its greatest prime factor in
the other. For the first six steps, the least-factor rule gives $2,3,7,43,13,53,5$ and the
greatest-factor rule gives $2,3,7,43,139,50207,340999$. The two different fifth terms come from
$1807=13\cdot139$. In the greatest-factor sequence, $1$ plus the product of the first five terms
is $251035=5\cdot50207$, and $1$ plus the product of the first six terms is
$12603664039=23\cdot1607\cdot340999$.

Source: K. Conrad, [*The infinitude of the primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/infinitudeofprimes.pdf),
§2, p. 2. The additional factorizations certifying the greatest-factor branch are derived here. -/
public theorem least_and_greatest_euclid_mullin_prefixes :
    let L : Fin 7 → ℕ := ![2,3,7,43,13,53,5]; let H : Fin 7 → ℕ := ![2,3,7,43,139,50207,340999]
    let next (s : Fin 7 → ℕ) (i : Fin 6) := (∏ j : Fin (i.val + 1), s ⟨j.val, by omega⟩) + 1
    (∀ i : Fin 6, Nat.minFac (next L i) = L ⟨i.val + 1, by omega⟩ ∧
      (next H i).primeFactors.sup id = H ⟨i.val + 1, by omega⟩) ∧
    next H 4 = 5 * 50207 ∧ next H 5 = 23 * 1607 * 340999 := by
  have facts : ∀ i : Fin 6, (start hi i).primeFactors =
      (![({3}:Finset ℕ),{7},{43},{13,139},{5,50207},{23,1607,340999}] : Fin 6 → Finset ℕ) i := by
    intro i; fin_cases i
    · exact (by decide : Nat.Prime 3).primeFactors
    · exact (by decide : Nat.Prime 7).primeFactors
    · exact (by decide : Nat.Prime 43).primeFactors
    · change (13*139:ℕ).primeFactors=_
      rw [Nat.primeFactors_mul (by decide) (by decide),(by decide : Nat.Prime 13).primeFactors,
        (by decide : Nat.Prime 139).primeFactors]; decide
    · change (5*50207:ℕ).primeFactors=_
      rw [Nat.primeFactors_mul (by decide) (by decide),(by decide : Nat.Prime 5).primeFactors,
        (by norm_num : Nat.Prime 50207).primeFactors]; decide
    · change (23*1607*340999:ℕ).primeFactors=_
      rw [Nat.primeFactors_mul (by decide) (by decide),Nat.primeFactors_mul (by decide) (by decide),
        (by decide : Nat.Prime 23).primeFactors,(by norm_num : Nat.Prime 1607).primeFactors,
        (by norm_num : Nat.Prime 340999).primeFactors]; decide
  refine ⟨?_,by decide +kernel⟩; intro i; constructor
  · exact (show ∀ j : Fin 6, Nat.minFac (start lo j)=lo ⟨j.val+1,by omega⟩ by decide +kernel) i
  · change (start hi i).primeFactors.sup id = hi _; rw [facts]
    revert i; decide +kernel

end MetaMathlibExt
