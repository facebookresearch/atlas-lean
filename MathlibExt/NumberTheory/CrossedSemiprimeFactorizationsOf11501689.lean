/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

/-! # Crossed two-by-two prime factorizations of 11501689 -/

namespace MetaMathlibExt

/-- **The integer 11501689 has exactly three unordered splittings into two semiprimes.**
The two splittings into $2747\cdot4187$ and $3239\cdot3551$ cross-refine by gcd
to the four different primes $41,67,79,53$. The third pairing is $2173\cdot5293$.
A semiprime here is a product of exactly two primes, counted with multiplicity.

Source: K. Conrad, [*Unique factorization in the integers and polynomials*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/uniquefactnZF%5BT%5D.pdf),
§2, p. 4, observation (2) following Example 2.4. The gcd matrix, third pairing, and
exhaustiveness are derived here. -/
public theorem crossed_semiprime_factorizations_of_11501689 :
    let n : ℕ := 11501689
    (Matrix.of fun i j : Fin 2 ↦ Nat.gcd (![2747,4187] i) (![3239,3551] j)) = !![41,67; 79,53] ∧
    n.primeFactorsList = [41,53,67,79] ∧ ∀ a b : ℕ,
      (a ≤ b ∧ a*b=n ∧ a.primeFactorsList.length=2 ∧ b.primeFactorsList.length=2) ↔
        (a,b) ∈ ([(2173,5293),(2747,4187),(3239,3551)] : List (ℕ × ℕ)) := by
  dsimp only
  refine ⟨?_,by decide +kernel,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro a b; constructor
    · rintro ⟨L,E,A,B⟩
      have small : a<3392 := by
        by_contra! h; have J := Nat.mul_le_mul h (h.trans L); omega
      have adv : a∣11501689 := ⟨b,E.symm⟩
      have ds : ((List.range 3392).filter fun t ↦ t∣11501689)=[1,41,53,67,79,2173,2747,3239] := by
        decide +kernel
      have mem : a∈([1,41,53,67,79,2173,2747,3239]:List ℕ) := by
        rw [← ds]; simp [small,adv]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      have apos : 0<a := by omega
      have bv : b=11501689/a := by rw [← E,Nat.mul_div_cancel_left _ apos]
      subst b; clear L E B
      rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert A <;> decide +kernel
    · intro h; simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

end MetaMathlibExt
