/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# An unramified compositum over two wildly ramified quadratic fields

The product of square roots of $2$ and $-6$ gives a square root of $-3$. A primitive
cube root of unity in the compositum forces a nontrivial residue extension. The two
ramification and residue lower bounds exhaust the available four dimensions.

## References

* Brian Conrad, Math 248A, *Tame ramification and composite fields*, Example 2.2, p. 2,
  <https://math.stanford.edu/~conrad/248APage/handouts/tamecomp.pdf>.
-/

namespace MathlibExt.NumberTheory

open Ideal Module Polynomial IntermediateField IsLocalRing
open scoped IntermediateField

private abbrev R := ℤ_[2]
private abbrev K := ℚ_[2]
private noncomputable abbrev O (A : Type*) [Field A] [Algebra R A] := integralClosure R A
private noncomputable abbrev p := maximalIdeal R

section
variable {A : Type*} [Field A] [Algebra K A] [FiniteDimensional K A] [Algebra R A]
  [IsScalarTower R K A]

omit [FiniteDimensional K A] in
private lemma tors : IsTorsionFree R A := by
  apply isTorsionFree_iff_algebraMap_injective.mpr
  rw [IsScalarTower.algebraMap_eq R K A]
  exact (algebraMap K A).injective.comp (IsFractionRing.injective R K)

private lemma fundamental (q : Ideal (O A)) [q.IsPrime] [q.LiesOver p] :
    q.ramificationIdx R * q.inertiaDeg R ≤ finrank K A := by
  classical
  let := tors (A := A)
  let := IsIntegralClosure.finite R K A (O A)
  let := IsIntegralClosure.module_free R K A (O A)
  let := (Algebra.QuasiFinite.finite_primesOver (S := O A) p).fintype
  rw [← IsIntegralClosure.rank R K A (O A),← Ideal.sum_ramification_inertia_eq_finrank p (O A)]
  exact Finset.single_le_sum (f := fun t : p.primesOver (O A) ↦
    t.val.ramificationIdx R*t.val.inertiaDeg R)
    (fun i _ ↦ Nat.zero_le _)
    (Finset.mem_univ (⟨q,inferInstance,inferInstance⟩ : p.primesOver (O A)))

private lemma wild (q : Ideal (O A)) [hq : q.IsPrime] [q.LiesOver p] (r : A)
    (h : r ^ 2 = 2 ∨ r ^ 2 = -6) : 2 ≤ q.ramificationIdx R := by
  let := tors (A := A)
  let := integralClosure.isDedekindDomain R K A
  let : CharZero A := charZero_of_injective_algebraMap (algebraMap K A).injective
  have ir : IsIntegral R r := by
    rcases h with h|h
    · refine ⟨X^2-2,by monicity!,?_⟩
      change aeval r (X^2-2 : R[X])=0
      simp only [map_sub,map_pow,aeval_X,map_ofNat,h]; ring
    · refine ⟨X^2+6,by monicity!,?_⟩
      change aeval r (X^2+6 : R[X])=0
      simp only [map_add,map_pow,aeval_X,map_ofNat,h]; ring
  let t : O A := ⟨r,ir⟩
  have eq : t^2=2 ∨ t^2= -6 := h.imp (fun e ↦ Subtype.ext e) (fun e ↦ Subtype.ext e)
  have map2 : p.map (algebraMap R (O A))=Ideal.span {2} := by
    rw [p,PadicInt.maximalIdeal_eq_span_p,map_span,Set.image_singleton]
    congr 2; exact map_ofNat _ 2
  have hn : p.map (algebraMap R (O A)) ≠ ⊥ := by rw [map2,ne_eq,span_singleton_eq_bot]; norm_num
  have sub := Ideal.map_le_of_le_comap (q.over_def p).le
  rw [map2] at sub; have two := (span_singleton_le_iff_mem q).mp sub
  rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p q hn]
  apply (Ideal.finiteMultiplicity hq.ne_top hn).le_multiplicity_of_pow_dvd
  rw [Ideal.dvd_iff_le,map2,span_singleton_le_iff_mem]
  have sqmem (v : O A) (hv : v ∈ q) : v^2 ∈ q^2 := by rw [sq,sq]; exact Ideal.mul_mem_mul hv hv
  rcases eq with e|e
  · exact e ▸ sqmem t (hq.mem_of_pow_mem 2 (e ▸ two))
  · have six : (-6:O A) ∈ q := by convert q.mul_mem_right (-3) two using 1; ring
    have tt := sqmem t (hq.mem_of_pow_mem 2 (e ▸ six))
    rw [e] at tt; convert (q^2).sub_mem ((q^2).neg_mem tt) (sqmem 2 two) using 1; ring

private lemma res (q : Ideal (O A)) [hq : q.IsMaximal] [q.LiesOver p] (z : A)
    (hz : z ^ 2 + z + 1 = 0) : 2 ≤ q.inertiaDeg R := by
  let := tors (A := A)
  let := IsIntegralClosure.finite R K A (O A)
  let := Ideal.Quotient.field p; let := Ideal.Quotient.field q
  by_contra! low
  have eq : q.inertiaDeg R=1 := by have := Ideal.inertiaDeg_pos q R; omega
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q] at eq
  let t : O A := ⟨z,X^2+X+1,by monicity!,by change aeval z (X^2+X+1 : R[X])=0; simpa using hz⟩
  have H : t^2+t+1=0 := Subtype.ext hz
  let h := Ideal.Quotient.mk q
  obtain ⟨y,hy⟩ := (Module.Free.bijective_algebraMap_of_finrank_eq_one eq).2 (h t)
  have Y : y^2+y+1=0 := by
    apply (algebraMap (R ⧸ p) (O A ⧸ q)).injective; rw [map_zero,map_add,map_add,map_pow,map_one,hy]
    simpa only [map_zero,map_add,map_pow,map_one] using congrArg h H
  let e : (R ⧸ p) ≃+* ZMod 2 := PadicInt.residueField
  have Z := congrArg e Y
  simp only [map_add,map_pow,map_one,map_zero] at Z
  exact (by decide : ∀ x : ZMod 2, x^2+x+1≠0) _ Z

end

private lemma deg {A : Type*} [Field A] [Algebra K A] (r : A) (h : r ^ 2 = 2 ∨ r ^ 2 = -6) :
    finrank K K⟮r⟯ ≤ 2 := by
  rcases h with h|h
  · have e : aeval r (X^2-2 : K[X])=0 := by simp only [map_sub,map_pow,aeval_X,map_ofNat,h]; ring
    rw [adjoin.finrank (⟨_,by monicity!,e⟩ : IsIntegral K r)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by
      apply Monic.ne_zero; monicity!)).trans (by compute_degree!)
  · have e : aeval r (X^2+6 : K[X])=0 := by simp only [map_add,map_pow,aeval_X,map_ofNat,h]; ring
    rw [adjoin.finrank (⟨_,by monicity!,e⟩ : IsIntegral K r)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by
      apply Monic.ne_zero; monicity!)).trans (by compute_degree!)

/-- **The compositum of the two dyadic fields of radicands 2 and −6 is unramified over each.**
Both quadratic fields are totally and wildly ramified over the 2-adics. In their
compositum the ramification index and residue degree over the base are both two;
relative to either quadratic subfield they are one and two, respectively.

Source: Brian Conrad, Math 248A, *Tame ramification and composite fields*, Example 2.2, p. 2,
<https://math.stanford.edu/~conrad/248APage/handouts/tamecomp.pdf>. -/
public theorem dyadic_ramification_cancellation (L : Type*) [Field L] [Algebra ℚ_[2] L]
    [FiniteDimensional ℚ_[2] L] [Algebra ℤ_[2] L] [IsScalarTower ℤ_[2] ℚ_[2] L]
    (x y : L) (hx : x ^ 2 = 2) (hy : y ^ 2 = -6) (gen : ℚ_[2]⟮x⟯ ⊔ ℚ_[2]⟮y⟯ = ⊤) :
    let B := integralClosure ℤ_[2] L
    ∃ Q : Ideal B, Q.IsMaximal ∧ Q.LiesOver (maximalIdeal ℤ_[2]) ∧
      ∀ Q : Ideal B, Q.IsMaximal → Q.LiesOver (maximalIdeal ℤ_[2]) →
      Q.ramificationIdx ℤ_[2]=2 ∧ Q.inertiaDeg ℤ_[2]=2 ∧
      ∀ t ∈ ({x,y} : Set L), let E := ℚ_[2]⟮t⟯
        let A := integralClosure ℤ_[2] E
        letI := (E.val.restrictScalars ℤ_[2]).mapIntegralClosure.toRingHom.toAlgebra
        (Q.under A).ramificationIdx ℤ_[2]=2 ∧ (Q.under A).inertiaDeg ℤ_[2]=1 ∧
          Q.ramificationIdx A=1 ∧ Q.inertiaDeg A=2 := by
  intro B
  let := tors (A := L)
  have free := IsIntegralClosure.module_free R K L B
  obtain ⟨Q,hQ,hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p
  refine ⟨Q,hQ,hOver,fun q hq lie ↦ ?_⟩
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let z := (x*y-2)/4
  have zz : z^2+z+1=0 := by dsimp [z]; field_simp; linear_combination y^2*hx + 2*hy
  have a := wild q x (Or.inl hx); have b := res q z zz; have ab := fundamental q
  have dim := IntermediateField.finrank_sup_le K⟮x⟯ K⟮y⟯
  rw [gen,IntermediateField.finrank_top'] at dim
  have lim := dim.trans (Nat.mul_le_mul (deg x (Or.inl hx)) (deg y (Or.inr hy)))
  have he : q.ramificationIdx R=2 := by nlinarith
  have hf : q.inertiaDeg R=2 := by nlinarith
  refine ⟨he,hf,?_⟩; intro t ht E A
  have root : t^2=2 ∨ t^2= -6 := by
    rcases ht with h|h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (Set.mem_singleton_iff.mp h ▸ hy)
  have rootE : (AdjoinSimple.gen K t)^2=2 ∨ (AdjoinSimple.gen K t)^2= -6 :=
    root.imp (fun e ↦ Subtype.ext e) (fun e ↦ Subtype.ext e)
  let : Algebra A B := (E.val.restrictScalars R).mapIntegralClosure.toRingHom.toAlgebra
  let : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsTorsionFree A B := isTorsionFree_iff_algebraMap_injective.mpr (fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun b : B ↦ (b : L)) h)))
  let := tors (A := E)
  let := integralClosure.isDedekindDomain R K E
  let := IsIntegralClosure.finite R K E A
  let j := q.under A
  have : j.LiesOver p := Ideal.LiesOver.tower_bot q j p
  have W := wild j (AdjoinSimple.gen K t) rootE
  have F := fundamental j; have dimE := deg t root
  have one := Ideal.inertiaDeg_pos j R
  have ej : j.ramificationIdx R=2 := by nlinarith
  have fj : j.inertiaDeg R=1 := by nlinarith
  have TE := Ideal.ramificationIdx_tower (R := R) j q
  have TF := Ideal.inertiaDeg_tower (R := R) j q
  rw [he,ej] at TE; rw [hf,fj] at TF; exact ⟨ej,fj,by omega,by omega⟩

end MathlibExt.NumberTheory
