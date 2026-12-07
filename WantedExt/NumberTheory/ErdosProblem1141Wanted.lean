/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/1141.lean` (google-deepmind/formal-conjectures, commit
19626ad1ec9541c5cc269028d78332a370fef553):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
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
(claimed disproved (unrefereed)); the assumed inputs (Pollack [Po17] Theorem 1.3 and a weakened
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

/--
Erdős Problem 1141 asks whether there are infinitely many $n$ such that $n-k^2$ is prime for all $k$
with $(n,k)=1$ and $k^2<n$. It is posed in Erdős Problems, Problem 1141 (erdosproblems.com/1141),
which reports (as of 28 November 2026) that “[a]n internal OpenAI model … has resolved this, proving
that for any integer $a\geq 1$ there are only finitely many $n$ such that $n-ak^2$ is prime for all
$k$ with $(k,n)=1$ and $ak^2<n$” (B. Alexeev, M. Putterman, M. Sawhney, M. Sellke, and G. Valiant,
arXiv:2604.06609, unrefereed).
-/
def infinitelyManyGood : Prop :=
  Infinite { n | Erdos1141Prop n }

/-- The conditional finiteness deduction (companion). -/
def conditionalFiniteness : Prop :=
  (pollack_1_3 ∧ mertens_third) → ¬ Infinite { n | Erdos1141Prop n }

/--
Claimed resolved false (unrefereed): APSSV Theorem 6.1: for fixed a >= 1 only finitely many n have n - a k^2 prime
for every k >= 1 with (k,n) = 1 and a k^2 < n. The case a = 1 is Erdos 1141, deduced
unconditionally (but ineffectively) from Pollack's Theorem 1.3. The site and database record
'disproved (Lean)'. The Lean also allows k = 0, which only matters at n = 1 (n = 1 becomes
non-good), so the infinitude claim is claimed refuted either way. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: Alexeev, Putterman,
Sawhney, Sellke, Valiant, arXiv:2604.06609, Section 6, Theorem 6.1 (via Pollack, Theorem 6.3 =
[Po17, Thm 1.3]), https://arxiv.org/abs/2604.06609v1; T. F. Bloom, Erdos Problem #1141 (last
edited 9 Apr 2026), https://www.erdosproblems.com/1141; formal proof linked from
formal-conjectures erdos_1141,
https://github.com/Jayyhk/erdos-lean/blob/main/problems/1141/Erdos1141.lean. Moved from
`OpenConjectures/NumberTheory/ErdosProblem1141`.
-/
public theorem_wanted infinitelyManyGood_refuted : ¬ infinitelyManyGood

end MathlibExt.NumberTheory.ErdosProblem1141Wanted
