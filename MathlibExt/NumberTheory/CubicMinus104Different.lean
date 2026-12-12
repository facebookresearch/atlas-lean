/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Wild and tame factors of the different in the cubic of discriminant minus 104

## References

* Keith Conrad, *The different ideal*, Examples 4.11, 4.14 and 4.25.
-/

open Polynomial Module
open scoped NumberField Matrix nonZeroDivisors
namespace NumberField

private lemma split_deriv {R : Type*} [CommRing R] (x : R) (h : x ^ 3 - x - 2 = 0) :
    (Ideal.span {2,x-1})^3*Ideal.span {13,x-10}=Ideal.span {3*x^2-1} := by
  let P : Ideal R := Ideal.span {2,x-1}
  let Q : Ideal R := Ideal.span {13,x-10}
  change P^3*Q=_; apply le_antisymm
  · rw [show P^3*Q=(P*P)*(P*Q) by ring]; dsimp only [P,Q]; rw [Ideal.span_pair_mul_span_pair,
      Ideal.span_pair_mul_span_pair,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,j,hj,rfl⟩
    rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      apply Ideal.mem_span_singleton.mpr
    · exact ⟨-6*x^2+18*x+4,by linear_combination (18*x-54)*h⟩
    · exact ⟨6*x^2-14*x-4,by linear_combination (-18*x+42)*h⟩
    · exact ⟨12*x^2-10*x-8,by linear_combination (-36*x+30)*h⟩
    · exact ⟨-10*x^2+8*x+8,by linear_combination (30*x-24)*h⟩
    · exact ⟨12*x^2-10*x-8,by linear_combination (-36*x+30)*h⟩
    · exact ⟨-10*x^2+8*x+8,by linear_combination (30*x-24)*h⟩
    · exact ⟨-11*x^2+7*x+16,by linear_combination (33*x-21)*h⟩
    · exact ⟨9*x^2-5*x-14,by linear_combination (-27*x+17)*h⟩
    · exact ⟨12*x^2-10*x-8,by linear_combination (-36*x+30)*h⟩
    · exact ⟨-10*x^2+8*x+8,by linear_combination (30*x-24)*h⟩
    · exact ⟨-11*x^2+7*x+16,by linear_combination (33*x-21)*h⟩
    · exact ⟨9*x^2-5*x-14,by linear_combination (-27*x+17)*h⟩
    · exact ⟨-11*x^2+7*x+16,by linear_combination (33*x-21)*h⟩
    · exact ⟨9*x^2-5*x-14,by linear_combination (-27*x+17)*h⟩
    · exact ⟨9*x^2-x-19,by linear_combination (-27*x+16)*h⟩
    · exact ⟨-7*x^2+16,by linear_combination (22*x-13)*h⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have a : x-1 ∈ P := Ideal.subset_span (by simp)
    have b : (2:R) ∈ P := Ideal.subset_span (by simp)
    have c : x-10 ∈ Q := Ideal.subset_span (by simp)
    have d : (13:R) ∈ Q := Ideal.subset_span (by simp)
    have i : 2*(x-1)^2*(x-10) ∈ P^3*Q := by
      rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.mul_mem_mul b (Ideal.pow_mem_pow a 2)) c
    have j := Ideal.mul_mem_mul (Ideal.pow_mem_pow a 3) d
    have k := Ideal.mul_mem_mul (Ideal.pow_mem_pow a 3) c
    have H : 3*x^2-1 = -(x^2*(2*(x-1)^2*(x-10))) -13*((x-1)^3*13)-16*((x-1)^3*(x-10)) := by
      linear_combination (2*x^2-8*x+5)*h
    rw [H]; exact (P^3*Q).sub_mem ((P^3*Q).sub_mem ((P^3*Q).neg_mem ((P^3*Q).mul_mem_left _ i))
      ((P^3*Q).mul_mem_left 13 j)) ((P^3*Q).mul_mem_left 16 k)

private lemma norm_pair {K : Type*} [Field K] [NumberField K] (b : PowerBasis ℤ (𝓞 K))
    (p : ℕ) (t : ℤ) (h : aeval (t : ZMod p) (minpoly ℤ b.gen) = 0) :
    Ideal.absNorm (Ideal.span {(p:𝓞 K),b.gen-(t:𝓞 K)})=p := by
  let v := (b.lift (t:ZMod p) h).toRingHom
  have vt : v b.gen=t := b.lift_gen ..
  let I : Ideal (𝓞 K) := Ideal.span {(p:𝓞 K),b.gen-(t:𝓞 K)}
  have ker : I=RingHom.ker v := by
    apply le_antisymm
    · apply Ideal.span_le.mpr; rintro _ (rfl|rfl)
      · change v p=0; rw [map_natCast,ZMod.natCast_self]
      · change v (b.gen-t)=0; rw [map_sub,map_intCast,vt,sub_self]
    · intro z hz; obtain ⟨q,rfl⟩ := b.exists_eq_aeval' z
      obtain ⟨d,e⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := t)
      have H := congrArg (aeval b.gen) e
      simp only [map_sub,map_mul,aeval_X,aeval_C,algebraMap_int_eq] at H
      have E := congrArg v H
      change v (aeval b.gen q - ((q.eval t:ℤ):𝓞 K))=v ((b.gen-(t:𝓞 K))*aeval b.gen d) at E
      rw [map_sub,map_intCast,map_mul,map_sub,map_intCast,vt,sub_self,zero_mul,
        RingHom.mem_ker.mp hz] at E
      have zero : ((q.eval t:ℤ):ZMod p)=0 := by simpa using E
      obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp zero
      have e₁ : aeval b.gen q = (b.gen-(t:𝓞 K))*aeval b.gen d+((q.eval t:ℤ):𝓞 K) := by
        linear_combination H
      rw [e₁,hc,Int.cast_mul,Int.cast_natCast]
      exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp)))
        (I.mul_mem_right _ (Ideal.subset_span (by simp)))
  have sur : Function.Surjective v := fun j => by
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective j; exact ⟨n,map_intCast v n⟩
  change Ideal.absNorm I=_; rw [Ideal.absNorm_apply]; change Nat.card ((𝓞 K) ⧸ I)=_
  rw [ker,Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,Nat.card_zmod]

/-- **The different has a cubic dyadic factor and a simple factor above thirteen.**
In the integral power basis of the cubic $\alpha^3=\alpha+2$, the different is generated
by $3\alpha^2-1$. Its prime factors are $(2,\alpha-1)$ with exponent three and
$(13,\alpha-10)$ with exponent one. The integral trace takes the value one at
$1-\alpha^2$, despite the wild ramification at two.

Source: Keith Conrad, [*The different ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), Examples 4.11, 4.14 and 4.25, pp. 11–12, 14, 18. The stated integral power basis is used as data. -/
public theorem cubic_minus_104_different_prime_exponents {K : Type*} [Field K] [NumberField K]
    (b : PowerBasis ℤ (𝓞 K)) (h : minpoly ℤ b.gen = X ^ 3 - X - C 2) :
    let x := b.gen; let P : Ideal (𝓞 K) := Ideal.span {2,x-1}
    let Q : Ideal (𝓞 K) := Ideal.span {13,x-10}
    differentIdeal ℤ (𝓞 K)=Ideal.span {3*x^2-1} ∧ differentIdeal ℤ (𝓞 K)=P^3*Q ∧
      Ideal.absNorm P=2 ∧ Ideal.absNorm Q=13 ∧ P.IsPrime ∧ Q.IsPrime ∧
      Algebra.trace ℤ (𝓞 K) (1-x^2)=1 := by
  classical
  intro x P Q
  have root := minpoly.aeval ℤ b.gen; rw [h] at root
  have rel : x^3-x-2=0 := by simpa only [map_sub,map_pow,aeval_X,aeval_C,map_ofNat,x] using root
  have top : Algebra.adjoin ℚ {(x:K)}=⊤ := by
    let d := b.basis.localizationLocalization ℚ ℤ⁰ K
    apply Subalgebra.toSubmodule_injective
    change _=⊤; apply top_unique
    rw [←d.span_eq]; apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change d i ∈ Algebra.adjoin ℚ {(x:K)}
    rw [show d i = algebraMap (𝓞 K) K (b.basis i) from Basis.localizationLocalization_apply ..]
    rw [b.basis_eq_pow,map_pow]; exact Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _
  have f := conductor_mul_differentIdeal ℤ ℚ K x top
  rw [conductor_eq_top_of_powerBasis b,Ideal.top_mul,h] at f
  have diff : differentIdeal ℤ (𝓞 K)=Ideal.span {3*x^2-1} := by
    simpa [derivative_X_pow,x,map_ofNat] using f
  have rootMod (p : ℕ) (t : ℤ) (H : (t:ZMod p)^3-t-2=0) : aeval (t:ZMod p) (minpoly ℤ b.gen)=0 := by
    rw [h]; simpa only [map_sub,map_pow,aeval_X,aeval_C,map_ofNat] using H
  have np : Ideal.absNorm P=2 := by simpa [P,x] using norm_pair b 2 1 (rootMod 2 1 (by decide))
  have nq : Ideal.absNorm Q=13 := by simpa [Q,x] using norm_pair b 13 10 (rootMod 13 10 (by decide))
  refine ⟨diff,diff.trans (split_deriv _ rel).symm,np,nq,
    Ideal.isPrime_of_irreducible_absNorm (by rw [np]; decide),
    Ideal.isPrime_of_irreducible_absNorm (by rw [nq]; decide),?_⟩
  have dim : b.dim=3 := by rw [←b.natDegree_minpoly,h]; compute_degree!
  let d := b.basis.reindex (finCongr dim)
  have bs (i : Fin 3) : d i = x^(i:ℕ) := by
    rw [show d i = b.basis ((finCongr dim).symm i) from Basis.reindex_apply ..,b.basis_eq_pow]; rfl
  let M : Matrix (Fin 3) (Fin 3) ℤ := !![1,-2,0;0,0,-2;-1,0,0]
  have tm : Algebra.leftMulMatrix d (1-x^2)=M := by
    ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul,bs]; fin_cases j
    · change d.repr ((1-x^2)*x^0) i=M i 0
      rw [show (1-x^2)*x^0=(1:ℤ) • d 0+(-1:ℤ) • d 2 by simp [bs,sub_eq_add_neg]]
      simp only [map_add,map_smul]; fin_cases i <;> simp [M]
    · change d.repr ((1-x^2)*x^1) i=M i 1
      rw [show (1-x^2)*x^1=(-2:ℤ) • d 0 by
        rw [bs]; simp only [Fin.val_zero,pow_zero,zsmul_eq_mul]
        push_cast; linear_combination -rel]
      simp only [map_smul]; fin_cases i <;> simp [M]
    · change d.repr ((1-x^2)*x^2) i=M i 2
      rw [show (1-x^2)*x^2=(-2:ℤ) • d 1 by
        rw [bs]; simp only [Fin.val_one,pow_one,zsmul_eq_mul]
        push_cast; linear_combination -x*rel]
      simp only [map_smul]; fin_cases i <;> simp [M]
  rw [Algebra.trace_eq_matrix_trace d,tm]; decide

end NumberField
