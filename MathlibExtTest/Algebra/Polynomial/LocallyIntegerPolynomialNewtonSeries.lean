/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.InterpolationPolyExchange
import Mathlib.Tactic.Ring

/-! # Tests for Newton series of locally integer polynomial functions -/

open MetaMathlibExt Polynomial

private def node (n : ℕ) : ℤ := 2 * (n : ℤ) - 1

private noncomputable def enumeration : ℕ ≃ Set.range node :=
  Equiv.ofInjective node (by intro m n h; dsimp [node] at h; omega)

private def coefficients : ℕ → ℤ
  | 0 => -2
  | 1 => 1
  | 2 => 2
  | _ => 0

private noncomputable def quadratic : ℤ[X] := C 2 * X ^ 2 + X - C 3

private noncomputable def series (a : ℕ → ℤ) (u : Set.range node) : ℤ :=
  ∑ k ∈ Finset.range (enumeration.symm u + 1),
    a k * ∏ i ∈ Finset.range k, ((u : ℤ) - enumeration i)

private theorem enumeration_val (n : ℕ) : ((enumeration n : Set.range node) : ℤ) = node n := rfl

-- Compute the Newton sum and the value of the quadratic separately, including at the first node.
private theorem series_eq_quadratic : series coefficients = fun u : Set.range node => quadratic.eval (u : ℤ) := by
  funext u
  obtain ⟨m, rfl⟩ := enumeration.surjective u
  simp only [series, Equiv.symm_apply_apply, enumeration_val]
  rcases m with _ | (_ | m)
  · norm_num [Finset.sum_range_succ, coefficients, quadratic, node]
  · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, coefficients, quadratic, node]
  · have hle : Finset.range 3 ⊆ Finset.range (m.succ.succ + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hle (fun k _ hk => ?_)]
    · norm_num [Finset.sum_range_succ, Finset.prod_range_succ, coefficients, quadratic, node]
      ring
    · have hk' : 3 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk'
      simp [coefficients, Nat.add_comm 3 d]

example : series coefficients ∈ lipSubring (Set.range node) :=
  mem_lipSubring_iff.mpr fun _ => ⟨quadratic, fun u _ => (congrFun series_eq_quadratic u).symm⟩

-- Independent recovery of the coefficients from the three values at -1, 1 and 3.
example (b : ℕ → ℤ)
    (hb : ∀ m ≤ 2, series b (enumeration m) = quadratic.eval (node m)) :
    b 0 = -2 ∧ b 1 = 1 ∧ b 2 = 2 := by
  have h₀ := hb 0 (by decide)
  have h₁ := hb 1 (by decide)
  have h₂ := hb 2 (by decide)
  norm_num [series, enumeration_val, Finset.sum_range_succ, Finset.prod_range_succ,
    quadratic, node] at h₀ h₁ h₂
  omega

example : ∃! a : ℕ → ℤ, series a = fun u : Set.range node => quadratic.eval (u : ℤ) :=
  (lipSubring_newton_series enumeration).2 _
    (mem_lipSubring_iff.mpr fun _ => ⟨quadratic, fun _ _ => rfl⟩)
