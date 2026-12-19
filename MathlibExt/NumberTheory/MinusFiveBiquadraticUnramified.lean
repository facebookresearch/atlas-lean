/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

/-!
# The unramified biquadratic extension of the minus-five field

## References

* J. S. Milne, *Algebraic Number Theory*, Remark 4.11.
-/

open Ideal IntermediateField Algebra Polynomial Module
open scoped NumberField IntermediateField
namespace NumberField

private lemma sqrt_degree {L : Type*} [Field L] [NumberField L] {x : L} {m : ℤ}
    (hx : x ^ 2 = m) (hm : ¬ IsSquare (m:ℚ)) : finrank ℚ ℚ⟮x⟯=2 := by
  let f : ℚ[X] := X^2-C (m:ℚ)
  have irr : Irreducible f := (irreducible_X_pow_sub_C_iff_of_prime Nat.prime_two).mpr (by
    intro b h; exact hm ⟨b,by simpa [pow_two] using h.symm⟩)
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have root : aeval x f=0 := by simp [f,hx]
  rw [adjoin.finrank ⟨f,mon,root⟩,←minpoly.eq_of_irreducible_of_monic irr root mon]
  exact natDegree_X_pow_sub_C _

/-- **Adjoining a square root of minus one to the minus-five field is unramified.**
The compositum of the Gaussian and square-root-of-five fields has degree two over the
minus-five field. Its relative different is the unit ideal; every finite ramification index
is one. This does not assert maximality among unramified abelian extensions.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf),
v3.08, Remark 4.11 and footnote 2, p. 72. The discriminant calculation using the coprime
quadratic discriminants and the tower formula is derived here. -/
public theorem minus_five_biquadratic_unramified_extension (L : Type*) [Field L] [NumberField L]
    (i s : L) (hi : i ^ 2 = -1) (hs : s ^ 2 = 5) (gen : ℚ⟮i⟯ ⊔ ℚ⟮s⟯ = ⊤) :
    let K := ℚ⟮i*s⟯
    finrank K L=2 ∧ K ⊔ ℚ⟮i⟯=⊤ ∧ (discr L).natAbs=400 ∧
      differentIdeal (𝓞 K) (𝓞 L)=⊤ ∧ ∀ P : Ideal (𝓞 L), P.IsPrime → P.ramificationIdx (𝓞 K)=1 := by
  intro K; let A := ℚ⟮i⟯; let B := ℚ⟮s⟯
  have ni : i≠0 := by intro h; rw [h] at hi; norm_num at hi
  have hθ : (i*s)^2= -5 := by rw [mul_pow,hi,hs]; ring
  have a : finrank ℚ A=2 := sqrt_degree (m := -1) (by simpa using hi) (by norm_num)
  have b : finrank ℚ B=2 := sqrt_degree (m := 5) (by simpa using hs) (by norm_num)
  have k : finrank ℚ K=2 := sqrt_degree (m := -5) (by simpa using hθ) (by norm_num)
  have da : discr A= -4 := by
    have h := discr_eq_of_sq_eq (K := A) (m := -1) a (θ := AdjoinSimple.gen ℚ i)
      (Subtype.ext (by simpa using hi))
      (by simp) (by decide); norm_num at h; exact h
  have db : discr B=5 := by
    have h := discr_eq_of_sq_eq (K := B) (m := 5) b (θ := AdjoinSimple.gen ℚ s) (Subtype.ext (by
      change s^2=((5:ℤ):L); exact_mod_cast hs))
      (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide); norm_num at h; exact h
  have dk : discr K= -20 := by
    have h := discr_eq_of_sq_eq (K := K) (m := -5) k (θ := AdjoinSimple.gen ℚ (i*s))
      (Subtype.ext (by
      change (i*s)^2=((-5:ℤ):L); exact_mod_cast hθ))
      (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide); norm_num at h; exact h
  let : IsQuadraticExtension ℚ A := ⟨a⟩
  have cop : IsCoprime (discr A) (discr B) := by rw [da,db]; exact ⟨1,1,by decide⟩
  have dis := linearDisjoint_of_isGalois_isCoprime_discr L A B cop
  have dl := natAbs_discr_eq_natAbs_discr_pow_mul_natAbs_discr_pow L A B dis gen
    (isCoprime_differentIdeal_of_isCoprime_discr L cop)
  rw [da,db,a,b] at dl; norm_num at dl
  have dim := dis.finrank_sup; rw [gen,finrank_top',a,b,←finrank_mul_finrank ℚ K L,k] at dim
  have d2 : finrank K L=2 := by omega
  have is : K⊔A=⊤ := by
    rw [←gen]; apply le_antisymm
    · apply sup_le _ le_sup_left; apply adjoin_simple_le_iff.mpr; exact (A⊔B).mul_mem
        ((le_sup_left : A≤A⊔B) (mem_adjoin_simple_self ℚ i))
        ((le_sup_right : B≤A⊔B) (mem_adjoin_simple_self ℚ s))
    · apply sup_le le_sup_right; apply adjoin_simple_le_iff.mpr
      simpa [ni] using (K⊔A).div_mem ((le_sup_left : K≤K⊔A) (mem_adjoin_simple_self ℚ (i*s)))
        ((le_sup_right : A≤K⊔A) (mem_adjoin_simple_self ℚ i))
  have tow := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  rw [dl,dk,d2] at tow; change 400=Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L))*400 at tow
  have one : differentIdeal (𝓞 K) (𝓞 L)=⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  refine ⟨d2,is,dl,one,?_⟩; intro P hP; let := hP
  let := FractionRing.liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have un : Algebra.IsUnramifiedAt (𝓞 K) P := not_dvd_differentIdeal_iff.mp (by
    rw [one,Ideal.dvd_iff_le]; exact fun h => hP.ne_top (top_unique h))
  exact P.ramificationIdx_eq_one _

end NumberField
