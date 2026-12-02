/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 1141
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

open Nat

set_option maxRecDepth 100000

namespace MathlibExt.NumberTheory.ErdosProblem1141Wanted

/-! Source record `FC-ErdosProblem1141`, ported from FormalConjectures
`ErdosProblems/1141.lean` (`theorem erdos_1141` and its two `assuming`
inputs) and checked against erdosproblems.com/1141. `DirichletCharacter`,
`MulChar.IsQuadratic`, and `Nat.Prime` decidability are Mathlib's. The
historical positive infinitude claim is preserved as `infinitelyManyGood`
(disproved); the assumed inputs (Pollack [Po17] Theorem 1.3 and a weakened
Mertens third theorem) and the conditional deduction are unregistered
companions. Status: claimed not to hold (unrefereed) ([APSSV26b], deduction formalised
[Or26]). -/

/-- Pollack's upper bound exponent for the first prime nonresidues. -/
noncomputable def residuePrimeUpperBound (m : ℕ) (ε : ℝ) : ℝ := (m : ℝ) ^ ((1 / 4 : ℝ) + ε)

/-- The primes `ℓ ≤ m^{1/4+ε}` with `χ(ℓ) = 1`. -/
noncomputable def residuePrimesUpTo (m : ℕ) (χ : DirichletCharacter ℂ m) (ε : ℝ) :
    Finset ℕ := by
  classical
  exact (Finset.range (⌈residuePrimeUpperBound m ε⌉₊ + 1)).filter fun ℓ =>
    ℓ.Prime ∧ (ℓ : ℝ) ≤ residuePrimeUpperBound m ε ∧ χ (ℓ : ZMod m) = 1

/-- Pollack [Po17] Theorem 1.3, as assumed by the linked deduction. -/
@[nolint defsWithUnderscore]
def pollack_1_3 : Prop :=
  ∀ (ε A : ℝ), 0 < ε → 0 < A →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ < m → ∀ χ : DirichletCharacter ℂ m, MulChar.IsQuadratic χ →
      Real.log m ^ A ≤ ((residuePrimesUpTo m χ ε).card : ℝ)

/-- Mertens' third theorem in the weakened assumed form. -/
@[nolint defsWithUnderscore]
def mertens_third : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    1 / (3 * Real.log n) ≤
      ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- `n` has `n - k^2` prime for all `k` coprime to `n` with `k^2 < n`. -/
def Erdos1141Prop (n : ℕ) : Prop :=
  ∀ k, k ^ 2 < n → Coprime n k → (n - k ^ 2).Prime

instance (n : ℕ) : Decidable (Erdos1141Prop n) :=
  decidable_of_iff (∀ k ≤ Nat.sqrt (n - 1), Coprime n k → (n - k ^ 2).Prime) <| by
    cases n with
    | zero => simp [Erdos1141Prop]
    | succ n' =>
      simp [Erdos1141Prop, Nat.le_sqrt, pow_two]

/-- Infinitely many such `n` exist (disproved). -/
def infinitelyManyGood : Prop :=
  Infinite { n | Erdos1141Prop n }

/-- The conditional finiteness deduction (companion). -/
def conditionalFiniteness : Prop :=
  (pollack_1_3 ∧ mertens_third) → ¬ Infinite { n | Erdos1141Prop n }

public theorem_wanted infinitelyManyGood_refuted : ¬ infinitelyManyGood

end MathlibExt.NumberTheory.ErdosProblem1141Wanted
