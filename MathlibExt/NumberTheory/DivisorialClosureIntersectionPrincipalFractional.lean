/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.FractionalIdeal.Inverse

/-! # The divisorial closure as a principal intersection -/

namespace MetaMathlibExt
open FractionalIdeal
open scoped nonZeroDivisors

private lemma inPrincipal {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {a x : K} (ha : a ≠ 0) :
    x ∈ spanSingleton R⁰ a ↔ x * a⁻¹ ∈ (1 : FractionalIdeal R⁰ K) := by
  rw [mem_spanSingleton,mem_one_iff]
  constructor
  · rintro ⟨z,h⟩; exact ⟨z,by rw [← h,Algebra.smul_def,mul_inv_cancel_right₀ ha]⟩
  · rintro ⟨z,h⟩; exact ⟨z,by rw [Algebra.smul_def,h,inv_mul_cancel_right₀ ha]⟩

/-- **The divisorial closure is the intersection of the principal fractional ideals above it.**
For a nonzero fractional ideal $I$ in the fraction field $K$ of a domain $R$, a fraction
belongs to $(R:(R:I))$ exactly when it lies in every nonzero principal fractional ideal
containing $I$. The fractional ideal need not be invertible.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 19, Proposition 19.7, p. 327. -/
public theorem divisorial_closure_intersection_principal_fractional (R K : Type*) [CommRing R]
    [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (I : FractionalIdeal R⁰ K)
    (hI : I ≠ 0) (x : K) : x ∈ I⁻¹⁻¹ ↔
    ∀ a : K, a ≠ 0 → I ≤ spanSingleton R⁰ a → x ∈ spanSingleton R⁰ a := by
  have hn : I⁻¹ ≠ 0 := fun h ↦ (bot_lt_mul_inv hI).ne' (by rw [h,mul_zero]; rfl)
  rw [mem_inv_iff hn]
  constructor
  · intro H a ha le; apply (inPrincipal ha).mpr; apply H
    rw [mem_inv_iff hI]; intro y hy; rw [mul_comm]; exact (inPrincipal ha).mp (le hy)
  · intro H y hy; by_cases yz : y = 0
    · simp [yz]
    · have le : I ≤ spanSingleton R⁰ y⁻¹ := by
        intro z hz; apply (inPrincipal (inv_ne_zero yz)).mpr
        simpa only [inv_inv,mul_comm] using (mem_inv_iff hI).mp hy z hz
      simpa only [inv_inv] using (inPrincipal (inv_ne_zero yz)).mp (H _ (inv_ne_zero yz) le)

end MetaMathlibExt
