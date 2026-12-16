/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.CubicHopf
import Mathlib.Tactic.NormNum

/-!
# Tests for `MathlibExt.Algebra.Polynomial.CubicHopf`

* `X³ + 3 X² + X + 3 = (X + 3)(X² + 1)` is on the Routh–Hurwitz boundary: its roots are `-3`, `i`
  and `-i`, and `i` is simple.
* `i` is not a root of `X³ + X² + X + 2`, where `a₀ = 2 ≠ a₂ a₁ = 1`: `roots_of_eq_mul` needs
  `a₀ = a₂ a₁`.
* `a₂ ≠ 0` is needed for the imaginary-axis clause: `X³ + X = X (X² + 1)` has the root `0`.
* A curve of roots of `λ³ + λ² + λ + μ`, for `μ` near `1`, passes through `i` at `μ = 1`, and its
  derivative there has real part `1/4`.
-/

open Polynomial

namespace MathlibExtTest.CubicHopf

open MathlibExt.CubicHopf

-- `√1 = 1`.
private lemma sqrt_one' : √(1 : ℝ) = 1 := Real.sqrt_one

-- `X³ + 3 X² + X + 3`: roots `-3`, `±i`, with `i` simple.
example : ∀ z : ℂ, (X ^ 3 + C ((3 : ℝ) : ℂ) * X ^ 2 + C ((1 : ℝ) : ℂ) * X +
    C ((3 : ℝ) : ℂ) : ℂ[X]).IsRoot z ↔ z = -3 ∨ z = Complex.I ∨ z = -Complex.I := by
  intro z
  have h := (roots_of_eq_mul (a₀ := 3) (a₁ := 1) (a₂ := 3) one_pos (by norm_num)).1 z
  simpa [sqrt_one'] using h

example : (X ^ 3 + C ((3 : ℝ) : ℂ) * X ^ 2 + C ((1 : ℝ) : ℂ) * X +
    C ((3 : ℝ) : ℂ) : ℂ[X]).rootMultiplicity Complex.I = 1 := by
  have h := (roots_of_eq_mul (a₀ := 3) (a₁ := 1) (a₂ := 3) one_pos (by norm_num)).2.1
  simpa [sqrt_one'] using h

-- `i` is not a root of `X³ + X² + X + 2` (`a₀ = 2 ≠ a₂ a₁ = 1`).
example : ¬ (X ^ 3 + C (1 : ℂ) * X ^ 2 + C (1 : ℂ) * X + C (2 : ℂ) : ℂ[X]).IsRoot Complex.I := by
  simp [IsRoot, pow_succ]
  norm_num

-- With `a₂ = 0`, `0` is a root on the imaginary axis other than `±i`.
example : (X ^ 3 + C ((0 : ℝ) : ℂ) * X ^ 2 + C ((1 : ℝ) : ℂ) * X +
    C ((0 : ℝ) : ℂ) : ℂ[X]).IsRoot 0 ∧ (0 : ℂ) ≠ Complex.I ∧ (0 : ℂ) ≠ -Complex.I := by
  refine ⟨by simp [IsRoot], ?_, ?_⟩
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

-- A curve of roots of `λ³ + λ² + λ + μ` through `i` at `μ = 1`: `Re λ' = 1 / (2 (1 + 1)) = 1/4`.
example : ∃ (lam : ℝ → ℂ) (lam' : ℂ),
    (∀ᶠ μ in nhds (1 : ℝ), lam μ ^ 3 + lam μ ^ 2 + lam μ + (μ : ℂ) = 0) ∧
    lam 1 = Complex.I ∧ HasDerivAt lam lam' 1 ∧ lam'.re = 1 / 4 := by
  obtain ⟨lam, lam', hroot, h0, hd, hre⟩ :=
    exists_root_curve (a₀ := fun μ => μ) (a₁ := 1) (a₂ := 1) (d := 1) (μ₀ := 1) one_pos
      (by norm_num) (hasDerivAt_id 1)
  refine ⟨lam, lam', ?_, by simpa [sqrt_one'] using h0, hd, ?_⟩
  · filter_upwards [hroot] with μ hμ
    simpa using hμ
  · rw [hre]
    norm_num

end MathlibExtTest.CubicHopf
