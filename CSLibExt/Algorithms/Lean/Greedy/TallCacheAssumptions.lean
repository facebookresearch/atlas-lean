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

/-- Predicates for admissible caches and for analysis of a configuration-independent
word-access trace against a supplied specification of its ideal-cache miss count. -/
structure TallCachePredicates where
  /-- Admissibility at a fixed real strength and a fixed real constant. -/
  admissible : ℝ → ℝ → Config → Prop
  /-- Simultaneous validity of a miss-count specification on all admissible caches and inputs. -/
  analyzes : {Input : Type u} → (Input → List ℕ) → (Config → Input → ℕ → Prop) → ℝ → ℝ → Prop

/-- **Tall-cache assumptions.** At real strength `ε > 0` and fixed constant `c > 0`, a cache
with `Z` words and lines of `L` words is admissible exactly when `c * L^(1 + ε) ≤ Z`,
equivalently `c * L^ε ≤ Z / L`. Here `Z = C.cacheWords`, `L = C.lineWords`, and division is
real division: this ratio measures the word budget in line-sized units, rather than the
floor-divided number of whole resident lines `C.lineCapacity`.

The standard case `ε = 1` is the uniform quadratic lower bound `c * L^2 ≤ Z`, written
`Z = Ω(L^2)` for cache families with a uniform positive constant. The same `ε` and `c` specify
the entire admissible domain. Analysis means that a supplied miss-count specification holds
for every admissible configuration and every input simultaneously. The algorithm is
represented by `accesses : Input → List ℕ`, which receives no cache configuration; its cost
is the existing `C.cacheMisses (accesses x)`.

Sources: Frigo, Leiserson, Prokop and Ramachandran, *Cache-Oblivious Algorithms*, FOCS 1999
and ACM Transactions on Algorithms 8(1), 2012; Brodal and Fagerberg,
*On the Limits of Cache-Obliviousness*, STOC 2003. -/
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
