/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Logic.Function.Basic

/-!
# Two-point interpolation in a function algebra

Let `A` be a function algebra over a field `K` on a set `X`: a set of functions `X → K` closed
under pointwise addition, multiplication and scalar multiplication, not necessarily containing the
constants (a `NonUnitalSubalgebra K (X → K)`). If `A` separates points and has no common zero,
then for distinct `x, y ∈ X` and any `u, v ∈ K` some `f ∈ A` has `f x = u` and `f y = v`.

With `g ∈ A` separating `x` and `y`, and `h, k ∈ A` not vanishing at `x` and `y` respectively,
the functions `U = g k - g(x) k` and `V = g h - g(y) h` lie in `A`, `U` vanishes at `x` but not
at `y`, and `V` vanishes at `y` but not at `x`; a linear combination of `U` and `V` interpolates.

## Main results

* `NonUnitalSubalgebra.exists_mem_apply_eq_apply_eq`

## References

* J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, version 6.3, §11.7,
  Proposition 11.7.11, p. 185, https://www.jirka.org/ra/.
-/

@[expose] public section

namespace NonUnitalSubalgebra

/-- **Two-point interpolation in a function algebra.** Let `K` be a field and `A` a function
algebra over `K` on a set `X` (a non-unital subalgebra of `X → K`). If `A` separates points and
has no common zero on `X`, then for distinct `x, y ∈ X` and arbitrary `u, v ∈ K` there is a single
`f ∈ A` with `f x = u` and `f y = v`.

Source: J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*, version 6.3,
§11.7, Proposition 11.7.11, p. 185, https://www.jirka.org/ra/ (stated there for `K = ℝ` or `ℂ`);
the proof is derived here. -/
theorem exists_mem_apply_eq_apply_eq {K X : Type*} [Field K]
    (A : NonUnitalSubalgebra K (X → K)) (hsep : (A : Set (X → K)).SeparatesPoints)
    (hnz : ∀ x, ∃ f ∈ A, f x ≠ 0) {x y : X} (hxy : x ≠ y) (u v : K) :
    ∃ f ∈ A, f x = u ∧ f y = v := by
  obtain ⟨g, hgA, hg⟩ := hsep hxy
  obtain ⟨h, hhA, hh⟩ := hnz x
  obtain ⟨k, hkA, hk⟩ := hnz y
  have hU : g * k - g x • k ∈ A := sub_mem (mul_mem hgA hkA) (SMulMemClass.smul_mem _ hkA)
  have hV : g * h - g y • h ∈ A := sub_mem (mul_mem hgA hhA) (SMulMemClass.smul_mem _ hhA)
  have hUx : (g * k - g x • k) x = 0 := by simp
  have hVy : (g * h - g y • h) y = 0 := by simp
  have hUy : (g * k - g x • k) y ≠ 0 := by
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hg)) hk
  have hVx : (g * h - g y • h) x ≠ 0 := by
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hg) hh
  refine ⟨(u / (g * h - g y • h) x) • (g * h - g y • h) +
      (v / (g * k - g x • k) y) • (g * k - g x • k),
    add_mem (SMulMemClass.smul_mem _ hV) (SMulMemClass.smul_mem _ hU), ?_, ?_⟩
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hUx, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero, div_mul_cancel₀ _ hVx]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hVy, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add, div_mul_cancel₀ _ hUy]

end NonUnitalSubalgebra
