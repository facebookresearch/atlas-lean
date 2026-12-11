/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Squarefree.Basic

/-! # The totient obstruction for divisors of a Carmichael number -/

namespace MetaMathlibExt

/-- **Every divisor of a Carmichael number is coprime to its totient.**
In particular a Carmichael number is coprime to its own totient, and no Carmichael number
is divisible by $21$.

Source: K. Conrad, [*Carmichael numbers and Korselt’s criterion*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/carmichaelkorselt.pdf),
Theorem 5(iv), pp. 3–4, discussion before Theorem 7 and Example 8, p. 4. -/
public theorem carmichael_divisor_totient_obstruction {n : ℕ} (h : n.IsCarmichaelNumber) :
    (∀ m : ℕ, m ∣ n → m.Coprime m.totient) ∧ n.Coprime n.totient ∧ ¬21 ∣ n := by
  obtain ⟨sf,K,_⟩ := (Nat.isCarmichaelNumber_iff_korselt n h.1).mp h
  have ne : n≠0 := by have := h.1; omega
  have cop : n.Coprime (n-1) := by
    have H := Nat.coprime_self_add_left.mpr (show Nat.Coprime 1 (n-1) by simp)
    rwa [show n-1+1=n by omega] at H
  have tot := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree sf] at tot
  have E : n.totient=∏ p ∈ n.primeFactors, (p-1) := by
    apply mul_left_cancel₀ ne; simpa [mul_comm] using tot
  have C : n.Coprime n.totient := by
    rw [E]; apply Nat.Coprime.prod_right
    intro p P; obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp P
    exact cop.of_dvd_right (K p prime dvd)
  have all (m : ℕ) (M : m∣n) := (C.of_dvd_left M).of_dvd_right (Nat.totient_dvd_of_dvd M)
  exact ⟨all,C,fun D ↦ (by decide : ¬Nat.Coprime 21 (Nat.totient 21)) (all 21 D)⟩

end MetaMathlibExt
