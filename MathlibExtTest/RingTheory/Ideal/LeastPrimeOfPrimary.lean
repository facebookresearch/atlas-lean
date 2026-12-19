/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Ideal.LeastPrimeOfPrimary

/-- The radical of a primary ideal lies in every prime ideal containing it. -/
example {A : Type*} [CommRing A] {Q P : Ideal A} (hQ : Q.IsPrimary) (hP : P.IsPrime)
    (hQP : Q ≤ P) : Q.radical ≤ P :=
  (Ideal.isLeast_radical_of_isPrimary hQ).2 ⟨hP, hQP⟩

/-- A prime ideal is primary, and it is the least prime containing itself. -/
example {A : Type*} [CommRing A] {P : Ideal A} (hP : P.IsPrime) :
    IsLeast {I : Ideal A | I.IsPrime ∧ P ≤ I} P :=
  by simpa [hP.radical] using Ideal.isLeast_radical_of_isPrimary hP.isPrimary

/-- The statement applies in a concrete ring: the zero ideal of `ℤ` is prime, hence primary. -/
example : IsLeast {I : Ideal ℤ | I.IsPrime ∧ (⊥ : Ideal ℤ) ≤ I} (⊥ : Ideal ℤ).radical :=
  Ideal.isLeast_radical_of_isPrimary Ideal.isPrime_bot.isPrimary
