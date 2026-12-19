/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum.IsSquare

/-! # Principality of the split dyadic primes in imaginary quadratic fields -/

namespace MetaMathlibExt
open Ideal NumberField Matrix
open scoped NumberField nonZeroDivisors Matrix

private lemma coord_norm {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (m : ℤ) (hm : ¬IsSquare m) (θ : K) (hθ : θ ^ 2 = m) (a b : ℚ) :
    Algebra.norm ℚ ((a:K)+b*θ) = a^2-m*b^2 := by
  classical
  have ind : LinearIndependent ℚ ![(1:K),θ] := by
    apply LinearIndependent.pair_iff.mpr; intro r s h
    simp only [Algebra.smul_def,mul_one,eq_ratCast] at h
    by_cases hs : s=0
    · subst s; simpa using h
    · exfalso; have hs' : (s:K)≠0 := by exact_mod_cast hs
      have he : θ=(((-r/s:ℚ):K)) := by
        push_cast; apply (eq_div_iff hs').mpr; linear_combination h
      have hh : (-r/s)^2=(m:ℚ) := by
        apply Rat.cast_injective (α := K); push_cast at he ⊢; rw [← he]; exact hθ
      exact hm (Rat.isSquare_intCast_iff.mp ⟨_,by simpa [sq] using hh.symm⟩)
  let e := basisOfLinearIndependentOfCardEqFinrank ind (by simp [hK])
  have he : ⇑e = ![(1:K),θ] := coe_basisOfLinearIndependentOfCardEqFinrank ..
  let M : Matrix (Fin 2) (Fin 2) ℚ := !![a,m*b;b,a]
  let z := (a:K)+b*θ
  have H (j : Fin 2) : z*e j=(M 0 j) • e 0 + (M 1 j) • e 1 := by
    simp only [he,Algebra.smul_def]; fin_cases j <;> dsimp [M,z] <;> push_cast
    · change ((a:K)+b*θ)*1=(a:K)*1+(b:K)*θ; ring
    · norm_num [eq_ratCast]; linear_combination (b:K)*hθ
  have hM : Algebra.leftMulMatrix e z=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,H]; fin_cases i <;> simp [Module.Basis.repr_self]
  change Algebra.norm ℚ z=_; rw [Algebra.norm_eq_matrix_det e,hM,det_fin_two]; dsimp [M]; ring

/-- **In this imaginary quadratic family, the dyadic primes are principal exactly at seven.**
Let $m>0$ be squarefree with $m\equiv7\pmod8$. In the ring of integers of
$\mathbb Q(\sqrt{-m})$, the ideal $(2)$ is the product of two distinct prime ideals, each of
absolute norm $2$. For every prime ideal above two, it is principal if and only if $m=7$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*](http://www.fen.bilkent.edu.tr/~franz/ant06/ant.pdf),
§2.5, Exercise, p. 32, and Exercise 2.19, p. 34 (not read; unverified), for the splitting of $2$;
§3.3, p. 41 (not read; unverified), for the norm $2$; and §3.3, Proposition 3.10, pp. 41–42, for
the principality. -/
public theorem imaginary_quadratic_split_dyadic_principal_seven
    {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (m : ℕ) (hs : Squarefree m) (hm : m % 8 = 7)
    (θ : K) (hθ : θ ^ 2 = -(m : K)) :
    (∃ P Q : Ideal (𝓞 K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧ span {(2 : 𝓞 K)} = P * Q ∧
      absNorm P = 2 ∧ absNorm Q = 2) ∧ ∀ P : Ideal (𝓞 K), P.IsPrime → (2 : 𝓞 K) ∈ P →
        (P.IsPrincipal ↔ m = 7) := by
  have hp : 0 < m := by omega
  have h4 : (-(m : ℤ)) % 4 = 1 := by omega
  have sf : Squarefree (-(m : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hs)
  have neg1 : -(m:ℤ) ≠ 1 := by omega
  have ht : θ^2 = ((-(m:ℤ) : ℤ):K) := by simpa using hθ
  have kd : kroneckerSym (discr K) 2 = 1 := by
    rw [discr_eq_of_sq_eq hK ht sf neg1,ite_eq_left h4,kroneckerSym_two,kroneckerAtTwo]
    rw [ite_eq_right (by omega),ite_eq_left (Or.inl (by omega))]
  obtain ⟨P,Q,pq,pP,pQ,fact,nP,nQ,_⟩ :=
    (primeDecomposition_kroneckerSym_discr hK Nat.prime_two).2.1 kd
  change span {(2 : 𝓞 K)} = P*Q at fact
  refine ⟨⟨P,Q,pq,pP,pQ,fact,nP,nQ⟩,?_⟩
  intro I pI hI
  have normI : absNorm I = 2 := by
    have le := (span_singleton_le_iff_mem I).mpr hI; rw [fact,pI.mul_le] at le
    have lift {J : Ideal (𝓞 K)} (pJ : J.IsPrime) (nJ : absNorm J = 2) (hl : J ≤ I) : J=I :=
      (pJ.isMaximal_of_ne_bot (by intro E; simp [E] at nJ)).eq_of_le pI.ne_top hl
    rcases le with le | le
    · rwa [← lift pP nP le]
    · rwa [← lift pQ nQ le]
  have coord (x : K) : x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ, x=a+b*((1+θ)/2) := by
    simpa [h4] using mem_integralClosure_iff_of_sq_eq hK ht sf neg1 x
  have ns : ¬ IsSquare (-(m:ℤ)) := by rintro ⟨u,hu⟩; nlinarith [sq_nonneg u]
  have nr := coord_norm hK (-(m:ℤ)) ns θ ht
  have normeq (z : 𝓞 K) (a b : ℤ) (ez : (z:K) = a+b*((1+θ)/2)) :
      4 * Algebra.norm ℤ z = (2*a+b)^2 + m*b^2 := by
    apply Int.cast_injective (α:=ℚ); push_cast; rw [Algebra.coe_norm_int]
    rw [ez,show (a:K)+b*((1+θ)/2)=((a+(b:ℚ)/2:ℚ):K)+((b/2:ℚ):K)*θ by push_cast; ring,nr]
    push_cast; ring
  constructor
  · rintro ⟨z,ez⟩; change I = span {z} at ez
    obtain ⟨a,b,e⟩ := (coord _).mp z.property
    have H := normeq z a b e
    rw [ez,absNorm_span_singleton,Int.natAbs_eq_iff] at normI
    have pos : 0 ≤ (m:ℤ)*b^2 := by positivity
    have E : (2*a+b)^2+(m:ℤ)*b^2=8 := by
      rcases normI with T|T <;> rw [T] at H <;> norm_num at H <;> nlinarith [sq_nonneg (2*a+b)]
    by_contra NE
    by_cases B : b=0
    · subst b; have H₂ : IsSquare (2:ℤ) := ⟨a,by nlinarith⟩
      exact (by norm_num : ¬ IsSquare (2:ℤ)) H₂
    · have b1 : (1:ℤ) ≤ b^2 := by rcases lt_or_gt_of_ne B with l|l <;> nlinarith
      nlinarith [show (8:ℤ) < m by omega, mul_nonneg (show 0≤(m:ℤ) by omega) (sub_nonneg.mpr b1),
        sq_nonneg (2*a+b)]
  · rintro rfl
    let w : 𝓞 K := ⟨(1+θ)/2,(coord _).mpr ⟨0,1,by simp⟩⟩
    have eq : w*(1-w)=2 := by
      apply RingOfIntegers.ext; change ((1+θ)/2)*(1-(1+θ)/2)=2
      push_cast at hθ; linear_combination -hθ/4
    have n1 : absNorm (span {w}) = 2 := by
      have H := normeq w 0 1 (by simp [w]); norm_num at H
      rw [absNorm_span_singleton,show Algebra.norm ℤ w = 2 by omega]; rfl
    have n2 : absNorm (span {1-w}) = 2 := by
      have H := normeq (1-w) 1 (-1) (by change 1-(1+θ)/2=_; push_cast; ring); norm_num at H
      rw [absNorm_span_singleton,show Algebra.norm ℤ (1-w) = 2 by omega]; rfl
    have prin {v : 𝓞 K} (nv : absNorm (span {v}) = 2) (hv : v ∈ I) : I.IsPrincipal := by
      have pr : (span {v}).IsPrime :=
        isPrime_of_irreducible_absNorm (nv ▸ Nat.prime_two.prime.irreducible)
      have max := pr.isMaximal_of_ne_bot (by intro E; simp [E] at nv)
      exact ⟨v,(max.eq_of_le pI.ne_top ((span_singleton_le_iff_mem I).mpr hv)).symm⟩
    rcases pI.mem_or_mem (eq ▸ hI) with H | H
    · exact prin n1 H
    · exact prin n2 H

end MetaMathlibExt
