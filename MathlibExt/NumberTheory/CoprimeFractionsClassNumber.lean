/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Bezout
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Tactic.LinearCombination

/-!
# Coprime fractions and class number one

## References

* K. Conrad, *Ideal classes and SL₂*, §2.
-/

namespace NumberField

/-- **Coprime fractions characterize class number one.** A number field $K$ has class number one
exactly when each $q\in K$ can be expressed as $a/b$ with $a,b$ in its ring of integers,
$b\ne0$, and $(a,b)$ the unit ideal. Coprimality here requires a Bézout relation, not merely
that all common divisors are units.

Source: K. Conrad, [*Ideal classes and SL₂*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf), §2, Theorem 2.1, p. 2. The zero fraction, not needed in the source, has presentation $0/1$. -/
public theorem classNumber_one_iff_coprime_fractions (K : Type*) [Field K] [NumberField K] :
    classNumber K = 1 ↔ ∀ q : K, ∃ a b : 𝓞 K, b ≠ 0 ∧ IsCoprime a b ∧ q = (a : K) / b := by
  rw [classNumber_eq_one_iff]
  constructor
  · intro hp q
    let a := IsFractionRing.num (𝓞 K) q
    let b := IsFractionRing.den (𝓞 K) q
    exact ⟨a, b, mem_nonZeroDivisors_iff_ne_zero.mp b.property,
      (IsFractionRing.num_den_reduced (𝓞 K) q).isCoprime, (IsFractionRing.mk'_num_den' _ q).symm⟩
  · intro H
    have : IsBezout (𝓞 K) := IsBezout.iff_span_pair_isPrincipal.mpr (by
      intro x y
      by_cases hy : y = 0
      · subst y; simpa using (inferInstance : (Ideal.span {x} : Ideal (𝓞 K)).IsPrincipal)
      obtain ⟨a, b, hb, ⟨u,v, huv⟩, he⟩ := H ((x : K) / y)
      have hxy : x*b = a*y := by
        apply Subtype.ext
        change (x : K) * b = (a : K) * y
        exact (div_eq_div_iff (by exact_mod_cast hy) (by exact_mod_cast hb)).mp he
      let g := u*x+v*y
      have hxg : x = a*g := by dsimp [g]; linear_combination -x*huv+v*hxy
      have hyg : y = b*g := by dsimp [g]; linear_combination -y*huv-u*hxy
      refine ⟨⟨g, le_antisymm ?_ ?_⟩⟩
      · refine Ideal.span_le.mpr ?_
        intro t ht; rcases ht with rfl | ht
        · exact Ideal.mem_span_singleton'.mpr ⟨a,hxg.symm⟩
        · obtain rfl := Set.mem_singleton_iff.mp ht
          exact Ideal.mem_span_singleton'.mpr ⟨b,hyg.symm⟩
      · exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_pair.mpr ⟨u,v,rfl⟩))
    infer_instance

end NumberField
