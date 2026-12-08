/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Trace.Basic

/-!
# Hyperbolic coordinates for the trace pairing

For a finite separable field extension `L / K` of degree `n`, the symmetric bilinear form
`(x, y) ↦ Tr_{L/K}(x₁ y₂ + x₂ y₁)` on `L × L` is equivalent to the standard hyperbolic form on
`Kⁿ × Kⁿ`: there are coordinates in which it reads `∑ i, x₁ᵢ y₂ᵢ + ∑ i, x₂ᵢ y₁ᵢ`. The coordinates use
a basis of `L` and its trace-dual basis.

## Main declarations

* `Algebra.exists_linearEquiv_trace_mul_add_mul_eq_sum`
-/

@[expose] public section

open scoped BigOperators

namespace Algebra

/-- For a finite separable extension `L / K`, there are linear coordinates `L × L ≃ Kⁿ × Kⁿ` in which
`Tr_{L/K}(x₁ y₂ + x₂ y₁)` is the hyperbolic form `∑ i, x₁ᵢ y₂ᵢ + ∑ i, x₂ᵢ y₁ᵢ`. -/
theorem exists_linearEquiv_trace_mul_add_mul_eq_sum
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ e : (L × L) ≃ₗ[K]
        ((Fin (Module.finrank K L) → K) ×
          (Fin (Module.finrank K L) → K)),
      ∀ x y : L × L,
        Algebra.trace K L (x.1 * y.2 + x.2 * y.1) =
          (∑ i, (e x).1 i * (e y).2 i) +
            ∑ i, (e x).2 i * (e y).1 i := by
  classical
  let b := Module.finBasis K L
  let e : (L × L) ≃ₗ[K]
      ((Fin (Module.finrank K L) → K) ×
        (Fin (Module.finrank K L) → K)) :=
    b.equivFun.prodCongr b.traceDual.equivFun
  refine ⟨e, ?_⟩
  have hpair (a c : L) :
      Algebra.trace K L (a * c) =
        ∑ i, b.equivFun a i * b.traceDual.equivFun c i := by
    calc
      Algebra.trace K L (a * c) =
          Algebra.trace K L ((∑ i, b.repr a i • b i) * c) := by
            rw [b.sum_repr]
      _ = ∑ i, b.repr a i * Algebra.trace K L (b i * c) := by
            rw [Finset.sum_mul, map_sum]
            congr 1
            funext i
            rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
      _ = ∑ i, b.equivFun a i * b.traceDual.equivFun c i := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [Module.Basis.equivFun_apply,
              Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, mul_comm]
  intro x y
  change Algebra.trace K L (x.1 * y.2 + x.2 * y.1) =
    (∑ i, b.equivFun x.1 i * b.traceDual.equivFun y.2 i) +
      ∑ i, b.traceDual.equivFun x.2 i * b.equivFun y.1 i
  rw [map_add, hpair x.1 y.2, hpair x.2 y.1]
  congr 1
  calc
    ∑ i, b.equivFun x.2 i * b.traceDual.equivFun y.1 i =
        Algebra.trace K L (x.2 * y.1) := (hpair x.2 y.1).symm
    _ = Algebra.trace K L (y.1 * x.2) := by rw [mul_comm]
    _ = ∑ i, b.equivFun y.1 i * b.traceDual.equivFun x.2 i := hpair y.1 x.2
    _ = ∑ i, b.traceDual.equivFun x.2 i * b.equivFun y.1 i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_comm]

end Algebra
