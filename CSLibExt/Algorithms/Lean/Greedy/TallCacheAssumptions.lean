/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IdealCache
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.NormNum

/-! # Tall-cache assumptions and simultaneous cache-oblivious analysis -/

public section

namespace Cslib.Algorithms.Lean.IdealCache

universe u

/-- Predicates for admissible cache configurations and for the validity of a miss-count
specification on every admissible cache and input, using a configuration-independent word-access
trace. The four laws of `tallCacheAssumptions` give one such pair of predicates. -/
structure TallCachePredicates where
  /-- Whether a cache qualifies at a given real strength `ε` and constant `c`. In the tall-cache
  construction this means `ε > 0`, `c > 0`, and `c * L^(1 + ε) ≤ Z`. The configuration supplies
  `1 ≤ L ≤ Z`, where `L` is the line length and `Z` the word budget. -/
  admissible : ℝ → ℝ → Config → Prop
  /-- Whether a configuration-independent word-access trace satisfies a supplied specification
  at `C.cacheMisses (accesses x)` for every admissible cache `C` and input `x`. In the tall-cache
  construction the strength `ε` and constant `c` must both be positive, even if the universal
  check is vacuous. -/
  analyzes : {Input : Type u} → (Input → List ℕ) → (Config → Input → ℕ → Prop) → ℝ → ℝ → Prop

/-- **Tall-cache assumptions.** For `C : Config`, write `Z = C.cacheWords` for the cache budget
in words and `L = C.lineWords` for the line length in words. The configuration requires
`1 ≤ L ≤ Z`. For a fixed real strength `ε` and constant `c`, admissibility means exactly
`ε > 0`, `c > 0`, and `c * L^(1 + ε) ≤ Z`. At `ε = 1` this is precisely `c > 0` and
`c * L^2 ≤ Z`, the usual quadratic lower bound (written `Z = Ω(L^2)` for a family with a
uniform positive constant).

The cited background is the tall-cache assumption in Frigo, Leiserson, Prokop and Ramachandran,
*Cache-Oblivious Algorithms*, FOCS 1999 and ACM Transactions on Algorithms 8(1), 2012,
and Brodal and Fagerberg, *On the Limits of Cache-Obliviousness*, STOC 2003.

The real-ratio formulation is derived here: since `L > 0`, the power-law inequality is
equivalent to `c * L^ε ≤ Z / L`, with the same positivity conditions. The real quotient `Z / L`
is the word budget in line-sized units, not the floor-divided number of whole lines
`C.lineCapacity`.

In the ATLAS trace contract, `accesses : Input → List ℕ` receives no cache configuration.
Analysis holds exactly if `ε > 0` and `c > 0` and the supplied specification holds at
`C.cacheMisses (accesses x)` for every admissible `C` and every input `x`, for the same `ε`
and `c` throughout. The strict positivity requirements hold even when the universal condition
is vacuous. -/
def tallCacheAssumptions :
    {P : TallCachePredicates.{u} //
      (∀ (ε c : ℝ) (C : Config), P.admissible ε c C ↔
        0 < ε ∧ 0 < c ∧ c * (C.lineWords : ℝ) ^ (1 + ε) ≤ (C.cacheWords : ℝ)) ∧
      (∀ (ε c : ℝ) (C : Config), P.admissible ε c C ↔
        0 < ε ∧ 0 < c ∧
          c * (C.lineWords : ℝ) ^ ε ≤ (C.cacheWords : ℝ) / (C.lineWords : ℝ)) ∧
      (∀ (c : ℝ) (C : Config), P.admissible 1 c C ↔
        0 < c ∧ c * (C.lineWords : ℝ) ^ (2 : ℕ) ≤ (C.cacheWords : ℝ)) ∧
      (∀ (Input : Type u) (accesses : Input → List ℕ)
        (claim : Config → Input → ℕ → Prop) (ε c : ℝ),
        P.analyzes accesses claim ε c ↔
          0 < ε ∧ 0 < c ∧ ∀ C : Config, P.admissible ε c C →
            ∀ x : Input, claim C x (C.cacheMisses (accesses x)))} := by
  let admissible (ε c : ℝ) (C : Config) : Prop :=
    0 < ε ∧ 0 < c ∧ c * (C.lineWords : ℝ) ^ (1 + ε) ≤ (C.cacheWords : ℝ)
  refine ⟨{
    admissible := admissible
    analyzes := fun {Input} accesses claim ε c =>
      0 < ε ∧ 0 < c ∧ ∀ C : Config, admissible ε c C →
        ∀ x : Input, claim C x (C.cacheMisses (accesses x))
  }, ?_, ?_, ?_, ?_⟩
  · intro ε c C
    rfl
  · intro ε c C
    have hL : (0 : ℝ) < C.lineWords := Nat.cast_pos.mpr C.lineWords_pos
    have hpow : (C.lineWords : ℝ) ^ (1 + ε) = (C.lineWords : ℝ) ^ ε * C.lineWords := by
      rw [add_comm (1 : ℝ) ε, Real.rpow_add hL, Real.rpow_one]
    change (0 < ε ∧ 0 < c ∧ c * (C.lineWords : ℝ) ^ (1 + ε) ≤ (C.cacheWords : ℝ)) ↔ _
    rw [hpow, ← mul_assoc, ← le_div_iff₀ hL]
  · intro c C
    change (0 < (1 : ℝ) ∧ 0 < c ∧
      c * (C.lineWords : ℝ) ^ ((1 : ℝ) + 1) ≤ (C.cacheWords : ℝ)) ↔ _
    have htwo : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
    rw [htwo, Real.rpow_natCast]
    simp only [zero_lt_one, true_and]
  · intro Input accesses claim ε c
    rfl

end Cslib.Algorithms.Lean.IdealCache
