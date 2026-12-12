/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Uniform seed lattice for five sign counters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, p. 76. Vadhan uses four-wise independent sign counters. The
finite-seed integrality test for a proposed five-sign table is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiveSignSeedLattice
open Finset

/-- **Unscaled atom numerator for a five-counter sign audit.** A negative-coordinate
mask $S$ has parity $(-1)^{|S|}$. The constant coefficient is $d$, the five leave-one-out
quartet coefficients are $a_i$ and the full-parity coefficient is $t$. Singleton,
pair and triple coefficients are zero. The atom mass before normalization is this
numerator divided by 32; nonnegative numerators are required for count semantics.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, p. 76. Vadhan uses four-wise independent sign counters. The
five-counter numerator with prescribed high moments is defined here. -/
def raw (d t : ℤ) (a : Fin 5 → ℤ) (S : Finset (Fin 5)) :=
  d+(-1)^S.card*(t+(∑ i,a i)-2*∑ i∈S,a i)

/-- **Seven modular checks certify uniform-seed counts for every one of the 32 masks.**
For integer replication $m$, all scaled numerators are divisible by 32 exactly when
the all-positive numerator vanishes modulo 32, each doubled scaled quartet agrees
with twice the scaled sum of the five quartets and the full-parity coefficient, and
four times that scaled sum vanishes modulo 32. For a nonnegative table this tests
integer seed counts at the proposed replication. The same equivalence holds without
positivity for signed tables; it does not assert that a proposed moment table is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, frequency-moment sign counters, p. 76. Vadhan uses sign counters for a frequency-moment
sketch. The seven-residue finite-seed criterion for this five-sign table is proved here. -/
theorem cert (d t m : ℤ) (a : Fin 5 → ℤ) :
    let B := m*(t+∑ i,a i); let D := m*d; let A := fun i ↦ m*a i
    (∀ S : Finset (Fin 5),(32:ℤ) ∣ m*raw d t a S) ↔
      32 ∣ D+B ∧ (∀ i,32 ∣ 2*(A i-B)) ∧ 32 ∣ 4*B := by
  intro B D A
  have expand (S : Finset (Fin 5)) : m*raw d t a S=D+(-1)^S.card*(B-2*∑ i∈S,A i) := by
    dsimp [raw,D,B,A]; rw [← mul_sum]; ring
  simp_rw [expand]; constructor
  · intro all; have base := all ∅
    simp only [card_empty,pow_zero,sum_empty,mul_zero,sub_zero,one_mul] at base
    have each (i : Fin 5) : 32 ∣ 2*(A i-B) := by
      have e := all {i}; simp only [card_singleton,pow_one,sum_singleton,neg_one_mul] at e
      convert dvd_sub e base using 1; ring
    have distinct : (0:Fin 5)≠1 := by decide
    have e : 32 ∣ D+(B-2*(A 0+A 1)) := by simpa [distinct] using all {(0:Fin 5),1}
    refine ⟨base,each,?_⟩
    have k := dvd_sub (dvd_sub (dvd_sub base e) (each 0)) (each 1)
    convert k using 1; ring
  · rintro ⟨base,each,four⟩ S
    have localSum : 32 ∣ 2*((∑ i∈S,A i)-(S.card:ℤ)*B) := by
      have h := dvd_sum (s := S) (fun i _ ↦ each i)
      convert h using 1
      change 2*((∑ i∈S,A i)-(S.card:ℤ)*B)=∑ i∈S,2*(A i-B)
      simp only [mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub]; ring
    rcases Nat.even_or_odd S.card with ⟨u,hu⟩|⟨u,hu⟩
    · have sign : (-1:ℤ)^S.card=1 := Even.neg_one_pow ⟨u,hu⟩
      rw [sign,one_mul]; have h := dvd_sub (dvd_sub base localSum) (dvd_mul_of_dvd_left four (u:ℤ))
      convert h using 1; rw [hu]; push_cast; ring
    · have sign : (-1:ℤ)^S.card= -1 := Odd.neg_one_pow ⟨u,hu⟩
      rw [sign,neg_one_mul]
      have h := dvd_add (dvd_add base localSum) (dvd_mul_of_dvd_left four (u:ℤ))
      convert h using 1; rw [hu]; push_cast; ring

end MathlibExt.Probability.FiveSignSeedLattice
