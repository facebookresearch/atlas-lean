/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# A Jacobi-type identity forces `1 - g` to have rank at most two

Let `g` be a linear endomorphism of a complex vector space and `κ` a bilinear form satisfying the cyclic
identity `κ x y (z - g z) + κ y z (x - g x) + κ z x (y - g y) = 0`. Then either `κ = 0` or the image of
`1 - g` is spanned by two of its vectors. (This is the rank condition for nonzero commutator parameters
in PBW deformations of skew group algebras.)

## Main declarations

* `LinearMap.eq_zero_or_exists_range_one_sub_le_span_pair`
-/

@[expose] public section

namespace LinearMap

/-- For a complex-linear endomorphism `g` and a complex-bilinear form `κ`, if
`κ x y • (z - g z) + κ y z • (x - g x) + κ z x • (y - g y) = 0` for all `x y z`, then `κ = 0` or
every `z - g z` lies in the span of `x - g x` and `y - g y` for some fixed `x`, `y`. -/
theorem eq_zero_or_exists_range_one_sub_le_span_pair
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (g : V →ₗ[ℂ] V)
    (κ : V →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (hjac : ∀ x y z,
      κ x y • (z - g z) + κ y z • (x - g x) +
        κ z x • (y - g y) = 0) :
    κ = 0 ∨
      ∃ x y, ∀ z,
        z - g z ∈
          Submodule.span ℂ ({x - g x, y - g y} : Set V) := by
  have hsupport :
      ∀ x y, κ x y ≠ 0 →
        ∀ z, z - g z ∈
          Submodule.span ℂ ({x - g x, y - g y} : Set V) := by
    intro x y hxy z
    let S : Submodule ℂ V :=
      Submodule.span ℂ ({x - g x, y - g y} : Set V)
    change z - g z ∈ S
    have hdx : x - g x ∈ S := by
      change x - g x ∈
        Submodule.span ℂ ({x - g x, y - g y} : Set V)
      exact Submodule.subset_span (by simp)
    have hdy : y - g y ∈ S := by
      change y - g y ∈
        Submodule.span ℂ ({x - g x, y - g y} : Set V)
      exact Submodule.subset_span (by simp)
    have hrest :
        κ y z • (x - g x) + κ z x • (y - g y) ∈ S :=
      S.add_mem (S.smul_mem (κ y z) hdx)
        (S.smul_mem (κ z x) hdy)
    have hzero :
        κ x y • (z - g z) +
            (κ y z • (x - g x) + κ z x • (y - g y)) = 0 := by
      simpa [add_assoc] using hjac x y z
    have hscaled : κ x y • (z - g z) ∈ S := by
      have heq :
          κ x y • (z - g z) =
            -(κ y z • (x - g x) + κ z x • (y - g y)) := by
        calc
          κ x y • (z - g z) =
              (κ x y • (z - g z) +
                (κ y z • (x - g x) + κ z x • (y - g y))) +
                -(κ y z • (x - g x) + κ z x • (y - g y)) := by
                  simp [add_assoc]
          _ = 0 +
                -(κ y z • (x - g x) + κ z x • (y - g y)) := by
                  rw [hzero]
          _ = -(κ y z • (x - g x) + κ z x • (y - g y)) := by
                  simp
      rw [heq]
      exact S.neg_mem hrest
    have hinv :
        (κ x y)⁻¹ • (κ x y • (z - g z)) ∈ S :=
      S.smul_mem (κ x y)⁻¹ hscaled
    simpa [smul_smul, hxy] using hinv
  by_cases hk : κ = 0
  · exact Or.inl hk
  · right
    by_contra hno
    apply hk
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [LinearMap.zero_apply]
    by_contra hxy
    exact hno ⟨x, y, hsupport x y hxy⟩

end LinearMap
