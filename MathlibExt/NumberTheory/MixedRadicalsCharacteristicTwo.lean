/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.Ring

/-!
# Square, cube and sixth roots of a rational function parameter in characteristic two

## References
* Robert B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Enrichment](https://web.archive.org/web/20210519211934id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Enrichment.pdf),
  §3.4, p. 9, with [Chapter 3](https://web.archive.org/web/20210519211916id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter3.pdf), Example 3.4.8, p. 14.
-/

namespace MetaMathlibExt
open Polynomial IntermediateField
open scoped IntermediateField
local notation "F" => RatFunc (ZMod 2)

/-- **A square root and a cube root generate the sixth-root field in characteristic two.**
Let $F=\mathbb F_2(t)$. In an extension field take $a$ with $a^6=t$. Then $a^3$ has minimal
polynomial $X^2-t$ and generates a purely inseparable extension, whereas $a^2$ is separable
over $F$. The two elements together generate precisely $F(a)$.

Source: R. B. Ash, [*Abstract Algebra: The Basic Graduate Year*, Enrichment](https://web.archive.org/web/20210519211934id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Enrichment.pdf),
§3.4, p. 9 and [Chapter 3](https://web.archive.org/web/20210519211916id_/https://faculty.math.illinois.edu/~r-ash/Algebra/Chapter3.pdf),
Example 3.4.8, p. 14. -/
public theorem mixed_radicals_in_characteristic_two (E : Type*) [Field E]
    [Algebra (RatFunc (ZMod 2)) E] (a : E)
    (ha : a ^ 6 = algebraMap (RatFunc (ZMod 2)) E RatFunc.X) :
    minpoly F (a ^ 3) = X ^ 2 - C RatFunc.X ∧ IsPurelyInseparable F F⟮a ^ 3⟯ ∧
      IsSeparable F (a ^ 2) ∧ adjoin F {a ^ 3,a ^ 2} = F⟮a⟯ := by
  have hX : (RatFunc.X : F) ≠ 0 := RatFunc.X_ne_zero
  have hn : a ≠ 0 := by
    intro e; rw [e,zero_pow (by decide)] at ha
    exact ((_root_.map_ne_zero (algebraMap F E)).mpr hX) ha.symm
  have hs : (a ^ 3) ^ 2 = algebraMap F E RatFunc.X := by rw [← pow_mul]; exact ha
  have hc : (a ^ 2) ^ 3 = algebraMap F E RatFunc.X := by rw [← pow_mul]; exact ha
  have hir : Irreducible (X ^ 2 - C (RatFunc.X : F)) := by
    apply irreducible_X_pow_sub_C_of_prime Nat.prime_two; intro b hb
    have bn : b ≠ 0 := by rintro rfl; rw [zero_pow (by decide)] at hb; exact hX hb.symm
    have e := congrArg RatFunc.intDegree hb
    rw [sq,RatFunc.intDegree_mul bn bn,RatFunc.intDegree_X] at e
    omega
  refine ⟨(minpoly.eq_of_irreducible_of_monic hir (by simp [hs])
    (monic_X_pow_sub_C _ (by decide))).symm,
    (isPurelyInseparable_adjoin_simple_iff_pow_mem F E 2).2 ⟨1,RatFunc.X,by simpa using hs.symm⟩,
    ?_,?_⟩
  · exact (separable_X_pow_sub_C' 2 3 RatFunc.X (by decide) hX).of_dvd
      (minpoly.dvd F _ (by simp [hc]))
  · apply le_antisymm
    · apply adjoin_le_iff.mpr; rintro _ (rfl|h)
      · exact pow_mem (mem_adjoin_simple_self F a) _
      · rw [Set.mem_singleton_iff] at h; subst_vars; exact pow_mem (mem_adjoin_simple_self F a) _
    · apply adjoin_simple_le_iff.mpr
      have H := (adjoin F {a^3,a^2}).div_mem
        (subset_adjoin F _ (by simp : a^3 ∈ ({a^3,a^2} : Set E)))
        (subset_adjoin F _ (by simp : a^2 ∈ ({a^3,a^2} : Set E)))
      rwa [show a^3/a^2=a by field_simp] at H

end MetaMathlibExt
