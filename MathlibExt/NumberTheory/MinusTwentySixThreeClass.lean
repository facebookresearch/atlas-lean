/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# An ideal class of order three in the field of square root of minus twenty-six

## References

* F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
  Fall 2003, §10, example after Theorem 10.1, p. 20.
-/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

open scoped Pointwise in
private lemma cube_span {R : Type*} [CommRing R] (z : R) (h : z ^ 2 = 2 * z - 27) :
    Ideal.span {3,z}^3=span {z} := by
  let I : Ideal R := span {3,z}
  have hz : z ∈ I := subset_span (by simp)
  have h3 : (3:R) ∈ I := subset_span (by simp)
  have h27 : z ∣ 3*3*3 := ⟨2-z,by linear_combination h⟩
  apply le_antisymm
  · rw [pow_succ,sq]
    simp only [span_mul_span]; apply span_le.mpr; intro t ht
    obtain ⟨r,hr,v,hv,rfl⟩ := Set.mem_mul.mp ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_mul.mp hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hv
    apply mem_span_singleton.mpr
    rcases hx with hh|hh <;> subst x <;> rcases hy with hh|hh <;> subst y <;>
      rcases hv with hh|hh <;> subst v
    all_goals first | exact h27 | exact ⟨3*3,by ring1⟩ | exact ⟨3*z,by ring1⟩ | exact ⟨z*z,by ring1⟩
  · apply (span_singleton_le_iff_mem _).mpr
    change z ∈ I^3
    have c3 : z^3 ∈ I^3 := Ideal.pow_mem_pow hz 3
    have t3 : (3:R)^3 ∈ I^3 := Ideal.pow_mem_pow h3 3
    have mix : (3:R)^2*z ∈ I^3 := mul_mem_mul (Ideal.pow_mem_pow h3 2) hz
    have H := (I^3).add_mem ((I^3).add_mem ((I^3).mul_mem_left (-2) c3)
      ((I^3).mul_mem_left (-5) mix)) ((I^3).mul_mem_left (-4) t3)
    convert H using 1; linear_combination (2*z+4)*h

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (θ : K) (hθ : θ ^ 2 = -26) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2+26*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    have hh : (r:K)^2+26*(s:K)^2=0 := by
      have hr : (r:K) = -(s:K)*θ := by linear_combination h
      rw [hr]; linear_combination (s:K)^2*hθ
    have H : r^2+26*s^2=0 := by exact_mod_cast hh
    constructor <;> nlinarith [sq_nonneg r,sq_nonneg s]
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,-26*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

private lemma cannot_norm_three (r s : ℤ) : r^2+26*s^2≠3 := by
  intro h; have hs : s=0 := by
    by_contra! hh; have hn := sq_pos_of_ne_zero hh; nlinarith [sq_nonneg r]
  subst s; norm_num at h
  have hb : -2 ≤ r ∧ r ≤ 2 := by
    constructor <;> by_contra! hh
    · nlinarith [mul_nonneg (by omega : 0 ≤ -r-2) (by omega : 0 ≤ -r+2)]
    · nlinarith [mul_nonneg (by omega : 0 ≤ r-2) (by omega : 0 ≤ r+2)]
  obtain ⟨_,_⟩ := hb; interval_cases r <;> norm_num at h

/-- **An explicit order-three class in the field of square root of minus twenty-six.**
Let $K$ be a quadratic number field with $\theta^2=-26$, let $R$ be its full ring of
integers, and set $P=(3,1+\theta)$ in $R$. This prime ideal has absolute norm three and
$P^3=(1+\theta)$. It is not principal, its ideal class has exact multiplicative order three,
and three divides the class number of $K$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§10, example after Theorem 10.1, p. 20. The specific ideal and its order are derived here. -/
public theorem minus_twenty_six_class_order_three {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (θ : K) (hθ : θ ^ 2 = -26) :
    ∃ w : 𝓞 K, (w:K)=θ ∧ let P := span ({3,1+w} : Set (𝓞 K))
      P.IsPrime ∧ absNorm P=3 ∧ P^3=span {1+w} ∧ ¬P.IsPrincipal ∧
        (∃ hP : P ∈ (Ideal (𝓞 K))⁰, orderOf (ClassGroup.mk0 ⟨P,hP⟩)=3) ∧ 3 ∣ classNumber K := by
  have sf : Squarefree (-26:ℤ) := Int.squarefree_natAbs.mp (by decide +kernel)
  have coord (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*θ := by
    simpa using mem_integralClosure_iff_of_sq_eq hK (m := -26) (by simpa using hθ) sf (by decide) x
  let w : 𝓞 K := ⟨θ,(coord θ).2 ⟨0,1,by simp⟩⟩
  let z := 1+w; let P : Ideal (𝓞 K) := span {3,z}
  have hz : z^2=2*z-27 := by
    apply RingOfIntegers.ext; change (1+θ)^2=2*(1+θ)-27; linear_combination hθ
  have hP := cube_span z hz
  have N (u : 𝓞 K) (a b : ℤ) (hu : (u:K)=a+b*θ) : Algebra.norm ℤ u=a^2+26*b^2 := by
    apply Int.cast_injective (α := ℚ); rw [Algebra.coe_norm_int,hu]; push_cast
    simpa only [Rat.cast_intCast] using coord_norm hK θ hθ (a:ℚ) (b:ℚ)
  have hNz : Algebra.norm ℤ z=27 := by
    convert N z 1 1 (by change 1+θ=(_ : K)+_*θ; norm_num) using 1; norm_num
  have h3 : absNorm P=3 := by
    apply Nat.pow_left_injective (by decide : 3 ≠ 0); change absNorm P^3=27
    rw [← map_pow]; change absNorm (span {3,z}^3)=27; rw [hP,absNorm_span_singleton,hNz]; decide
  have hn : ¬P.IsPrincipal := by
    rintro ⟨u,hu⟩; change P=span {u} at hu
    obtain ⟨a,b,h⟩ := (coord _).mp u.property
    rw [hu,absNorm_span_singleton,N u a b h,Int.natAbs_eq_iff] at h3
    rcases h3 with h3|h3
    · exact cannot_norm_three a b h3
    · change a^2+26*b^2= -3 at h3; nlinarith [sq_nonneg a,sq_nonneg b]
  have hnon : P ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero fun h ↦ hn (h ▸ bot_isPrincipal)
  let c := ClassGroup.mk0 ⟨P,hnon⟩
  have hc : c^3=1 := by
    change (ClassGroup.mk0 ⟨P,hnon⟩)^3=1
    rw [← map_pow,SubmonoidClass.mk_pow,ClassGroup.mk0_eq_one_iff]
    exact ⟨z,hP⟩
  have ho : orderOf c=3 := orderOf_eq_prime hc (fun h ↦ hn ((ClassGroup.mk0_eq_one_iff hnon).mp h))
  refine ⟨w,rfl,isPrime_of_irreducible_absNorm ?_,h3,hP,hn,⟨hnon,ho⟩,?_⟩
  · change Irreducible (absNorm P); rw [h3]; exact Nat.prime_three.prime.irreducible
  · rw [← ho]; exact orderOf_dvd_card

/-- **Two pairs of integral points on the Mordell curve with parameter twenty-six.**
The integers $(3,\pm1)$ and $(35,\pm207)$ satisfy $y^2=x^3-26$.

Source: F. Lemmermeyer, [*Quadratic number fields*](http://www.fen.bilkent.edu.tr/~franz/ant-st.pdf),
§10, example after Theorem 10.1, p. 20. The coordinates are derived here from the parameter
formulas and checked in the original equation. -/
public theorem minus_twenty_six_mordell_pairs :
    ((3:ℤ)^3-26=1^2 ∧ (3:ℤ)^3-26=(-1)^2) ∧ ((35:ℤ)^3-26=207^2 ∧ (35:ℤ)^3-26=(-207)^2) := by decide

end MetaMathlibExt
