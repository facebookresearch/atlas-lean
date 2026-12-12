/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.Tactic.LinearCombination

/-! # Steinitz reduction for a pair of fractional ideals -/

namespace MetaMathlibExt
open FractionalIdeal
open scoped nonZeroDivisors

private theorem comax {R : Type*} [CommRing R] (A B : Ideal R) (h : IsCoprime A B) :
    Nonempty ((A × B) ≃ₗ[R] (R × ↥(A*B))) := by
  obtain ⟨a,ha,b,hb,H⟩ := Ideal.isCoprime_iff_exists.mp h
  refine ⟨?_⟩
  exact
    { toFun := fun ⟨x,y⟩ ↦
        (x+y,⟨(x:R)*b - a*y,(A*B).sub_mem (Ideal.mul_mem_mul x.property hb)
          (Ideal.mul_mem_mul ha y.property)⟩)
      invFun := fun ⟨r,z⟩ ↦
        (⟨r*a+z,A.add_mem (A.mul_mem_left _ ha) (Ideal.mul_le_left z.property)⟩,
          ⟨r*b-z,B.sub_mem (B.mul_mem_left _ hb) (Ideal.mul_le_right z.property)⟩)
      left_inv := by
        rintro ⟨x,y⟩; apply Prod.ext <;> apply Subtype.ext
        · change ((x:R)+y)*a+(x*b-a*y) = x; linear_combination (x:R)*H
        · change ((x:R)+y)*b-(x*b-a*y) = y; linear_combination (y:R)*H
      right_inv := by
        rintro ⟨r,z⟩; apply Prod.ext
        · change r*a+z+(r*b-z)=r; linear_combination r*H
        · apply Subtype.ext; change (r*a+z)*b-a*(r*b-z)=z; linear_combination (z:R)*H
      map_add' := by
        rintro ⟨x,y⟩ ⟨u,v⟩; apply Prod.ext
        · change (x+u : R) + (y+v) = _; change _ = (x+y : R) + (u+v); ring
        · apply Subtype.ext; change ((x:R)+u)*b-a*(y+v)=((x:R)*b-a*y)+(u*b-a*v); ring
      map_smul' := by
        rintro r ⟨x,y⟩; apply Prod.ext
        · change r*(x:R)+r*y=r*(x+y); ring
        · apply Subtype.ext; change r*(x:R)*b-a*(r*y)=r*(x*b-a*y); ring }


private noncomputable def scale {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {I J : FractionalIdeal R⁰ K} (c : K) (hc : c ≠ 0)
    (H : J = spanSingleton R⁰ c * I) : I ≃ₗ[R] J := by
  obtain ⟨onto,into⟩ := eq_spanSingleton_mul.mp H
  let f : I →ₗ[R] J :=
    { toFun := fun x ↦ ⟨c*x,into x x.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (mul_add ..)
      map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm ..) }
  apply LinearEquiv.ofBijective f; constructor
  · intro x y h; exact Subtype.ext (mul_left_cancel₀ hc (congrArg Subtype.val h))
  · intro y; obtain ⟨x,hx,e⟩ := onto y y.property; exact ⟨⟨x,hx⟩,Subtype.ext e⟩

private noncomputable def intoFrac {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (A : Ideal R) : A ≃ₗ[R] ↥((A : FractionalIdeal R⁰ K) : Submodule R K) :=
  Submodule.equivMapOfInjective (Algebra.linearMap R K) (IsFractionRing.injective R K) A

/-- **A sum of two fractional ideals is isomorphic to the ring plus their product.**
Let $I,J$ be nonzero fractional ideals of a Dedekind domain $R$. As $R$-modules, their direct
sum is isomorphic to $R\oplus IJ$.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 20, Lemma 20.17, p. 341, the two-ideal case. -/
public theorem dedekind_two_fractional_ideals_steinitz_sum (R K : Type*) [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] (I J : FractionalIdeal R⁰ K)
    (hI : I ≠ 0) (hJ : J ≠ 0) :
    Nonempty ((I × J) ≃ₗ[R] (R × ↥((I * J : FractionalIdeal R⁰ K) : Submodule R K))) := by
  obtain ⟨a,A,ha,ea⟩ := I.exists_eq_spanSingleton_mul
  obtain ⟨b,B,hb,eb⟩ := J.exists_eq_spanSingleton_mul
  have hA : A ≠ ⊥ := fun e ↦ hI (by simp [ea,e])
  have hB : B ≠ ⊥ := fun e ↦ hJ (by simp [eb,e])
  let B' : (Ideal R)⁰ := ⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr hB⟩
  obtain ⟨C,hC,hco⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 B') hA
  obtain ⟨k,hk,H⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring K).mp hC
  let u := (algebraMap R K a)⁻¹
  let v := (algebraMap R K b)⁻¹*k
  have hu : u ≠ 0 := inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr ha)
  have hv : v ≠ 0 := mul_ne_zero
    (inv_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb)) hk
  have ej : J = spanSingleton R⁰ v * ↑(C : Ideal R) := by
    change spanSingleton R⁰ k * ↑(C : Ideal R) = (B : FractionalIdeal R⁰ K) at H
    rw [eb,← H]; simp [v,mul_assoc]
  have ep : I*J = spanSingleton R⁰ (u*v) * ↑(A * (C : Ideal R)) := by
    rw [ea,ej,coeIdeal_mul,map_mul (spanSingleton R⁰) u v]
    dsimp only [u]; ac_rfl
  let i := (intoFrac (K := K) A).trans (scale u hu ea)
  let j := (intoFrac (K := K) (C : Ideal R)).trans (scale v hv ej)
  let p := (intoFrac (K := K) (A * (C : Ideal R))).trans (scale (u*v) (mul_ne_zero hu hv) ep)
  obtain ⟨e⟩ := comax A _ hco.symm
  exact ⟨(i.symm.prodCongr j.symm).trans (e.trans ((LinearEquiv.refl R R).prodCongr p))⟩

end MetaMathlibExt
