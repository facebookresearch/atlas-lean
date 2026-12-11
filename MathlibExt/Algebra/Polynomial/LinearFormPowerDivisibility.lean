/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# An obstruction to divisibility by products of powers of linear forms

Let `ℓ₁ = θ₁ X + θ₂` and `ℓ₂ = ρ₁ X + ρ₂` be non-proportional linear polynomials over a field
(`ρ₁ θ₂ - ρ₂ θ₁ ≠ 0`) and `m, n ≥ 1`. A polynomial `∑ᵢ cᵢ ℓ₁^(m+n-i) ℓ₂^i` with `c₀ ≠ 0` and
`c_{m+n} ≠ 0` is never divisible by `ℓ₁^m ℓ₂^n`: evaluating at a root of `ℓ₁` (or of `ℓ₂` when
`ℓ₁` is constant) leaves only the extreme term, which does not vanish.
-/

@[expose] public section

open Polynomial

namespace Polynomial

/-- For non-proportional linear forms `ℓ₁ = θ₁ X + θ₂`, `ℓ₂ = ρ₁ X + ρ₂` and `m, n ≥ 1`, the form
`∑ᵢ cᵢ ℓ₁^(m+n-i) ℓ₂^i` with `c₀ ≠ 0` and `c_{m+n} ≠ 0` is not divisible by `ℓ₁^m ℓ₂^n`. -/
theorem not_exists_sum_C_mul_pow_mul_pow_eq_pow_mul_pow_mul
    {K : Type*} [Field K]
    (ρ₁ ρ₂ θ₁ θ₂ : K)
    (m n : ℕ)
    (hm : m ≠ 0)
    (hn : n ≠ 0)
    (c : Fin (m + n + 1) → K)
    (hc₀ : c 0 ≠ 0)
    (hcₙ : c ⟨m + n, by omega⟩ ≠ 0)
    (hdet : ρ₁ * θ₂ - ρ₂ * θ₁ ≠ 0) :
    ¬ ∃ p : Polynomial K,
      (∑ i : Fin (m + n + 1),
        C (c i) * (C θ₁ * X + C θ₂) ^ (m + n - (i : ℕ)) *
          (C ρ₁ * X + C ρ₂) ^ (i : ℕ)) =
      ((C θ₁ * X + C θ₂) ^ m *
        (C ρ₁ * X + C ρ₂) ^ n) * p := by
  rintro ⟨p, hp⟩
  classical
  by_cases hθ₁ : θ₁ = 0
  · have hρ₁ : ρ₁ ≠ 0 := by
      intro h
      apply hdet
      simp [h, hθ₁]
    have hθ₂ : θ₂ ≠ 0 := by
      intro h
      apply hdet
      simp [h, hθ₁]
    let x : K := -ρ₂ / ρ₁
    have hroot : ρ₁ * x + ρ₂ = 0 := by
      dsimp [x]
      field_simp
      ring
    have he := congrArg (Polynomial.evalRingHom x) hp
    simp only [map_sum, Polynomial.coe_evalRingHom] at he
    change
      (∑ i : Fin (m + n + 1),
        (C (c i) * (C θ₁ * X + C θ₂) ^ (m + n - (i : ℕ)) *
          (C ρ₁ * X + C ρ₂) ^ (i : ℕ)).eval x) =
        ((C θ₁ * X + C θ₂) ^ m *
          (C ρ₁ * X + C ρ₂) ^ n * p).eval x at he
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X] at he
    simp only [hroot, hθ₁, zero_mul, zero_add] at he
    have hsum :
        (∑ i : Fin (m + n + 1),
          c i * θ₂ ^ (m + n - (i : ℕ)) * 0 ^ (i : ℕ)) =
          c 0 * θ₂ ^ (m + n) := by
      rw [Fintype.sum_eq_single 0]
      · simp
      · intro b hb0
        have hbne : (b : ℕ) ≠ 0 := by
          exact_mod_cast hb0
        simp [hbne]
    rw [hsum] at he
    simp [hn] at he
    exact hθ₂ (he.resolve_left hc₀)
  · let x : K := -θ₂ / θ₁
    have hroot : θ₁ * x + θ₂ = 0 := by
      dsimp [x]
      field_simp
      ring
    have hB : ρ₁ * x + ρ₂ ≠ 0 := by
      intro h
      apply hdet
      dsimp [x] at h
      field_simp at h
      linear_combination -h
    have he := congrArg (Polynomial.evalRingHom x) hp
    simp only [map_sum, Polynomial.coe_evalRingHom] at he
    change
      (∑ i : Fin (m + n + 1),
        (C (c i) * (C θ₁ * X + C θ₂) ^ (m + n - (i : ℕ)) *
          (C ρ₁ * X + C ρ₂) ^ (i : ℕ)).eval x) =
        ((C θ₁ * X + C θ₂) ^ m *
          (C ρ₁ * X + C ρ₂) ^ n * p).eval x at he
    simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X] at he
    rw [hroot] at he
    have hsum :
        (∑ i : Fin (m + n + 1),
          c i * 0 ^ (m + n - (i : ℕ)) *
            (ρ₁ * x + ρ₂) ^ (i : ℕ)) =
          c ⟨m + n, by omega⟩ * (ρ₁ * x + ρ₂) ^ (m + n) := by
      classical
      let top : Fin (m + n + 1) := ⟨m + n, by omega⟩
      rw [Fintype.sum_eq_single top]
      · simp [top]
      · intro b hbtop
        have hlt : Nat.lt (b : ℕ) (m + n) := by
          have hle : (b : ℕ) ≤ m + n := by omega
          apply lt_of_le_of_ne hle
          intro heq
          apply hbtop
          apply Fin.ext
          exact heq
        have hne : m + n - (b : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt hlt
        simp [hne]
    rw [hsum] at he
    simp [hm] at he
    exact hB (he.resolve_left hcₙ)

end Polynomial
